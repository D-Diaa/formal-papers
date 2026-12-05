module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.PreVariation
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Algebra.Order.Disjointed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Non-Additive Set Functions, Variation, Semivariation, and Atoms

This module develops the theory of real-valued and normed-space-valued non-additive set functions
on measurable spaces, Drewnowski submeasures, total variation and semivariation, Li–Yasuda's
condition (E) and Egoroff theorem, variation-setwise convergence, and Li–Mesiar–Pap's unique
point localization on Borel atoms.

## Main declarations

- `MeasureTheory.IsMonotoneSetFun`, `MeasureTheory.IsSubadditiveSetFun`,
  `MeasureTheory.IsSubmeasure`, `MeasureTheory.IsSigmaSubadditiveReal`,
  `MeasureTheory.IsFinitelyAdditiveSetFun`, `MeasureTheory.IsSigmaAdditiveSetFun`:
  monotonicity, subadditivity, Drewnowski submeasures, and finite/countable additivity.
- `MeasureTheory.IsOrderContinuousSetFun`, `MeasureTheory.IsOrderContinuousENNReal`,
  `MeasureTheory.IsExhaustiveSetFun`, `MeasureTheory.IsExhaustiveENNReal`,
  `MeasureTheory.IsNullAdditiveSetFun`, `MeasureTheory.HasPropertySigma`,
  `MeasureTheory.HasConditionE`, `MeasureTheory.HasConditionEReal`,
  `MeasureTheory.AeSetFun`, `MeasureTheory.AeENNReal`,
  `MeasureTheory.IsSetFunAtom`, `MeasureTheory.IsRegularBorelSetFun`:
  continuity, exhaustivity, null-additivity, property (σ), condition (E), almost-everywhere
  predicates, atoms, and Borel regularity.
- `MeasureTheory.setVariation`, `MeasureTheory.HasFiniteSetVariation`,
  `MeasureTheory.setSemivariation`, `MeasureTheory.variationMeasure`:
  total variation, finite variation, measurable-cover outer variation, and induced variation
  measure.
- `MeasureTheory.tendstoUniformlyOn_of_hasConditionE`,
  `MeasureTheory.tendsto_measure_ge_of_hasConditionE`:
  Li–Yasuda Egoroff theorem and convergence in measure under condition (E).
- `MeasureTheory.TendstoSetVariation`,
  `MeasureTheory.existsUnique_mem_atom_of_isRegularBorelSetFun`:
  variation-setwise convergence and Li–Mesiar–Pap's unique atom point theorem.
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Core Set-Function Predicates -/

section CorePredicates

variable {S : Type*} [MeasurableSpace S]

/-- A real-valued set function `ν` is monotone on measurable sets if `A ⊆ B` implies `ν A ≤ ν B`
for all measurable `A, B`. -/
def IsMonotoneSetFun (ν : Set S → ℝ) : Prop :=
  ∀ ⦃A B : Set S⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → ν A ≤ ν B

lemma isMonotoneSetFun_def (ν : Set S → ℝ) : IsMonotoneSetFun ν =
    (∀ ⦃A B : Set S⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → ν A ≤ ν B) := rfl

lemma isMonotoneSetFun_iff {ν : Set S → ℝ} : IsMonotoneSetFun ν ↔
    ∀ ⦃A B : Set S⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → ν A ≤ ν B := Iff.rfl

/-- Monotonicity evaluation of `IsMonotoneSetFun`. -/
theorem IsMonotoneSetFun.mono {ν : Set S → ℝ} (h : IsMonotoneSetFun ν) {A B : Set S}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) : ν A ≤ ν B := h hA hB hAB

/-- A real-valued set function `ν` is disjointly subadditive on measurable sets:
`ν (A ∪ B) ≤ ν A + ν B` for disjoint measurable `A, B`. (For Drewnowski submeasures, full union
subadditivity on arbitrary measurable sets follows in `IsSubmeasure.union_le`.) -/
def IsSubadditiveSetFun (ν : Set S → ℝ) : Prop :=
  ∀ ⦃A B : Set S⦄, MeasurableSet A → MeasurableSet B → Disjoint A B → ν (A ∪ B) ≤ ν A + ν B

lemma isSubadditiveSetFun_def (ν : Set S → ℝ) : IsSubadditiveSetFun ν = (∀ ⦃A B : Set S⦄,
    MeasurableSet A → MeasurableSet B → Disjoint A B → ν (A ∪ B) ≤ ν A + ν B) := rfl

lemma isSubadditiveSetFun_iff {ν : Set S → ℝ} : IsSubadditiveSetFun ν ↔
    ∀ ⦃A B : Set S⦄, MeasurableSet A → MeasurableSet B → Disjoint A B →
      ν (A ∪ B) ≤ ν A + ν B := Iff.rfl

/-- A real-valued set function `ν` is a Drewnowski submeasure if `ν ∅ = 0`, it is nonnegative
on measurable sets, monotone on measurable sets, and disjointly subadditive. -/
def IsSubmeasure (ν : Set S → ℝ) : Prop :=
  ν ∅ = 0 ∧ (∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A) ∧
    IsMonotoneSetFun ν ∧ IsSubadditiveSetFun ν

lemma isSubmeasure_def (ν : Set S → ℝ) : IsSubmeasure ν = (ν ∅ = 0 ∧
    (∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A) ∧ IsMonotoneSetFun ν ∧ IsSubadditiveSetFun ν) := rfl

lemma isSubmeasure_iff {ν : Set S → ℝ} : IsSubmeasure ν ↔ ν ∅ = 0 ∧
    (∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A) ∧ IsMonotoneSetFun ν ∧ IsSubadditiveSetFun ν :=
  Iff.rfl

/-- The empty set has zero value under a Drewnowski submeasure. -/
theorem IsSubmeasure.map_empty {ν : Set S → ℝ} (h : IsSubmeasure ν) : ν ∅ = 0 := h.1

/-- Nonnegativity of a Drewnowski submeasure on measurable sets. -/
theorem IsSubmeasure.nonneg {ν : Set S → ℝ} (h : IsSubmeasure ν) {A : Set S}
    (hA : MeasurableSet A) : 0 ≤ ν A := h.2.1 hA

/-- Monotonicity of a Drewnowski submeasure on measurable sets. -/
theorem IsSubmeasure.isMonotoneSetFun {ν : Set S → ℝ} (h : IsSubmeasure ν) :
    IsMonotoneSetFun ν := h.2.2.1

/-- Disjoint subadditivity of a Drewnowski submeasure on measurable sets. -/
theorem IsSubmeasure.isSubadditiveSetFun {ν : Set S → ℝ} (h : IsSubmeasure ν) :
    IsSubadditiveSetFun ν := h.2.2.2

/-- A Drewnowski submeasure satisfies `ν (A ∪ B) ≤ ν A + ν B` for arbitrary measurable sets. -/
theorem IsSubmeasure.union_le {ν : Set S → ℝ} (h : IsSubmeasure ν) {A B : Set S}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : ν (A ∪ B) ≤ ν A + ν B := by
  have hdiff : MeasurableSet (B \ A) := hB.diff hA
  calc ν (A ∪ B) = ν (A ∪ (B \ A)) := by rw [union_sdiff_self]
    _ ≤ ν A + ν (B \ A) := h.isSubadditiveSetFun hA hdiff disjoint_sdiff_self_right
    _ ≤ ν A + ν B := add_le_add le_rfl (h.isMonotoneSetFun hdiff hB sdiff_subset)

/-- Finite union subadditivity of a Drewnowski submeasure over any `Finset` of measurable sets. -/
theorem IsSubmeasure.biUnion_finset_le {ι : Type*} {ν : Set S → ℝ} (h : IsSubmeasure ν)
    (I : Finset ι) {A : ι → Set S} (hA : ∀ i ∈ I, MeasurableSet (A i)) :
    ν (⋃ i ∈ I, A i) ≤ ∑ i ∈ I, ν (A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [h.map_empty]
  | @insert j s hj ih =>
    have hAs : ∀ i ∈ s, MeasurableSet (A i) := fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
    exact (h.union_le (hA j (Finset.mem_insert_self j s)) (s.measurableSet_biUnion hAs)).trans
      (add_le_add le_rfl (ih hAs))

/-- A real-valued set function `ν` is σ-subadditive on pairwise disjoint measurable sets if
`ENNReal.ofReal (ν (⋃ n, A n)) ≤ ∑' n, ENNReal.ofReal (ν (A n))`. -/
def IsSigmaSubadditiveReal (ν : Set S → ℝ) : Prop :=
  ∀ (A : ℕ → Set S), (∀ n, MeasurableSet (A n)) → Pairwise (Function.onFun Disjoint A) →
    ENNReal.ofReal (ν (⋃ n, A n)) ≤ ∑' n, ENNReal.ofReal (ν (A n))

lemma isSigmaSubadditiveReal_def (ν : Set S → ℝ) : IsSigmaSubadditiveReal ν =
    (∀ (A : ℕ → Set S), (∀ n, MeasurableSet (A n)) → Pairwise (Function.onFun Disjoint A) →
      ENNReal.ofReal (ν (⋃ n, A n)) ≤ ∑' n, ENNReal.ofReal (ν (A n))) := rfl

lemma isSigmaSubadditiveReal_iff {ν : Set S → ℝ} : IsSigmaSubadditiveReal ν ↔
    ∀ (A : ℕ → Set S), (∀ n, MeasurableSet (A n)) → Pairwise (Function.onFun Disjoint A) →
      ENNReal.ofReal (ν (⋃ n, A n)) ≤ ∑' n, ENNReal.ofReal (ν (A n)) := Iff.rfl

/-- `IsSigmaSubadditiveReal ν` agrees with Mathlib's `IsSigmaSubadditiveSetFun` applied to
`fun A ↦ ENNReal.ofReal (ν A)`. -/
theorem isSigmaSubadditiveReal_iff_ofReal {ν : Set S → ℝ} :
    IsSigmaSubadditiveReal ν ↔ IsSigmaSubadditiveSetFun (fun A ↦ ENNReal.ofReal (ν A)) :=
  ⟨fun h s hs ↦ h (fun i ↦ (s i).1) (fun i ↦ (s i).2) hs,
    fun h A hA hdisj ↦ h (fun i ↦ ⟨A i, hA i⟩) hdisj⟩

/-- For a nonnegative set function, `IsSigmaSubadditiveReal ν` is equivalent to real `tsum`
subadditivity on summable pairwise disjoint measurable sequences. -/
theorem isSigmaSubadditiveReal_iff_real {ν : Set S → ℝ}
    (hnonneg : ∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A) : IsSigmaSubadditiveReal ν ↔
      ∀ (A : ℕ → Set S), (∀ n, MeasurableSet (A n)) → Pairwise (Function.onFun Disjoint A) →
        Summable (fun n ↦ ν (A n)) → ν (⋃ n, A n) ≤ ∑' n, ν (A n) := by
  constructor
  · intro h A hA hdisj hsum
    have hnn : ∀ n, 0 ≤ ν (A n) := fun n ↦ hnonneg (hA n)
    have hle := h A hA hdisj
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hnn)).mp hle
  · intro h A hA hdisj
    have hnn : ∀ n, 0 ≤ ν (A n) := fun n ↦ hnonneg (hA n)
    by_cases hsum : Summable (fun n ↦ ν (A n))
    · rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
      exact ENNReal.ofReal_le_ofReal (h A hA hdisj hsum)
    · have htop : ∑' n, ENNReal.ofReal (ν (A n)) = ⊤ := by
        simp only [ENNReal.ofReal]; rw [ENNReal.tsum_coe_eq_top_iff_not_summable_coe]
        intro hs; apply hsum
        refine hs.congr fun n ↦ ?_; simp [Real.coe_toNNReal', max_eq_left (hnn n)]
      rw [htop]; exact le_top

private lemma two_pair_iUnion {α : Type*} {A B : Set α} :
    (⋃ n : ℕ, match n with | 0 => A | 1 => B | _ + 2 => ∅) = A ∪ B := by
  ext x; simp only [mem_iUnion, mem_union]
  exact ⟨fun ⟨n, hx⟩ ↦ by rcases n with _ | _ | n <;> simp_all,
    fun h ↦ h.elim (fun hx ↦ ⟨0, hx⟩) (fun hx ↦ ⟨1, hx⟩)⟩

/-- Countable disjoint subadditivity with `ν ∅ = 0` and nonnegativity implies finite disjoint
subadditivity. -/
theorem IsSigmaSubadditiveReal.isSubadditiveSetFun {ν : Set S → ℝ}
    (h : IsSigmaSubadditiveReal ν) (h0 : ν ∅ = 0)
    (hnonneg : ∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A) : IsSubadditiveSetFun ν := by
  intro A B hA hB hAB
  let C : ℕ → Set S | 0 => A | 1 => B | _ + 2 => ∅
  have hC : ∀ n, MeasurableSet (C n) := by rintro (_ | _ | n) <;> simp [C, hA, hB]
  have hdisj : Pairwise (Function.onFun Disjoint C) := fun i j hij ↦ by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all [Function.onFun, C, hAB.symm]
  have htsum : ∑' n, ENNReal.ofReal (ν (C n)) = ENNReal.ofReal (ν A) + ENNReal.ofReal (ν B) := by
    rw [tsum_eq_sum (s := {0, 1})]
    · simp [C]
    · rintro (_ | _ | n) hn
      · exact False.elim (hn (by simp))
      · exact False.elim (hn (by simp))
      · simp [C, h0]
  have hle := h C hC hdisj
  rw [show (⋃ n, C n) = A ∪ B from @two_pair_iUnion S A B, htsum,
    ← ENNReal.ofReal_add (hnonneg hA) (hnonneg hB)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hnonneg hA) (hnonneg hB))).mp hle

/-- Non-disjoint countable union subadditivity of a monotone σ-subadditive set function via
`disjointed`. -/
theorem IsSigmaSubadditiveReal.ofReal_iUnion_le {ν : Set S → ℝ}
    (h : IsSigmaSubadditiveReal ν) (hmono : IsMonotoneSetFun ν)
    {E : ℕ → Set S} (hE : ∀ n, MeasurableSet (E n)) :
    ENNReal.ofReal (ν (⋃ n, E n)) ≤ ∑' n, ENNReal.ofReal (ν (E n)) := by
  have hdisj_meas : ∀ n, MeasurableSet (disjointed E n) := MeasurableSet.disjointed hE
  calc ENNReal.ofReal (ν (⋃ n, E n))
      = ENNReal.ofReal (ν (⋃ n, disjointed E n)) := by rw [iUnion_disjointed]
    _ ≤ ∑' n, ENNReal.ofReal (ν (disjointed E n)) :=
        h (disjointed E) hdisj_meas (disjoint_disjointed E)
    _ ≤ ∑' n, ENNReal.ofReal (ν (E n)) := tsum_le_tsum fun n ↦
        ENNReal.ofReal_le_ofReal <| hmono (hdisj_meas n) (hE n) (disjointed_subset E n)

/-- Real `tsum` non-disjoint countable union subadditivity of a monotone nonnegative
σ-subadditive set function. -/
theorem IsSigmaSubadditiveReal.iUnion_le {ν : Set S → ℝ}
    (h : IsSigmaSubadditiveReal ν) (hmono : IsMonotoneSetFun ν)
    (hnonneg : ∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A)
    {E : ℕ → Set S} (hE : ∀ n, MeasurableSet (E n)) (hsum : Summable (fun n ↦ ν (E n))) :
    ν (⋃ n, E n) ≤ ∑' n, ν (E n) := by
  have hnn : ∀ n, 0 ≤ ν (E n) := fun n ↦ hnonneg (hE n)
  have hle := h.ofReal_iUnion_le hmono hE
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hnn)).mp hle

/-- A real-valued set function `ν` is finitely additive on measurable sets if `ν ∅ = 0` and
`ν (A ∪ B) = ν A + ν B` for disjoint measurable sets `A, B`. -/
def IsFinitelyAdditiveSetFun (ν : Set S → ℝ) : Prop :=
  ν ∅ = 0 ∧ ∀ ⦃A B : Set S⦄, MeasurableSet A → MeasurableSet B → Disjoint A B →
    ν (A ∪ B) = ν A + ν B

lemma isFinitelyAdditiveSetFun_def (ν : Set S → ℝ) : IsFinitelyAdditiveSetFun ν =
    (ν ∅ = 0 ∧ ∀ ⦃A B : Set S⦄, MeasurableSet A → MeasurableSet B → Disjoint A B →
      ν (A ∪ B) = ν A + ν B) := rfl

lemma isFinitelyAdditiveSetFun_iff {ν : Set S → ℝ} : IsFinitelyAdditiveSetFun ν ↔
    ν ∅ = 0 ∧ ∀ ⦃A B : Set S⦄, MeasurableSet A → MeasurableSet B → Disjoint A B →
      ν (A ∪ B) = ν A + ν B := Iff.rfl

/-- Finite disjoint union additivity of `IsFinitelyAdditiveSetFun` over a `Finset`. -/
theorem IsFinitelyAdditiveSetFun.biUnion_finset_eq {ι : Type*} {ν : Set S → ℝ}
    (h : IsFinitelyAdditiveSetFun ν) (I : Finset ι) {A : ι → Set S}
    (hA : ∀ i ∈ I, MeasurableSet (A i)) (hdisj : (I : Set ι).PairwiseDisjoint A) :
    ν (⋃ i ∈ I, A i) = ∑ i ∈ I, ν (A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [h.1]
  | @insert j s hj ih =>
    have hAs : ∀ i ∈ s, MeasurableSet (A i) := fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    have hdisj_j : Disjoint (A j) (⋃ i ∈ s, A i) := disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj (Finset.mem_insert_self j s) (Finset.mem_insert_of_mem hi)
        (ne_of_mem_of_not_mem hi hj).symm
    rw [Finset.set_biUnion_insert, h.2 (hA j (Finset.mem_insert_self j s))
      (s.measurableSet_biUnion hAs) hdisj_j,
      ih hAs (hdisj.subset (Finset.subset_insert j s)), Finset.sum_insert hj]

/-- Every finitely additive set function is finitely subadditive. -/
theorem IsFinitelyAdditiveSetFun.isSubadditiveSetFun {ν : Set S → ℝ}
    (h : IsFinitelyAdditiveSetFun ν) : IsSubadditiveSetFun ν := fun _ _ hA hB hAB ↦
  (h.2 hA hB hAB).le

/-- Every nonnegative finitely additive set function is monotone on measurable sets. -/
theorem IsFinitelyAdditiveSetFun.isMonotoneSetFun {ν : Set S → ℝ}
    (h : IsFinitelyAdditiveSetFun ν) (hnonneg : ∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A) :
    IsMonotoneSetFun ν := fun A B hA hB hAB ↦ by
  have hdiff : MeasurableSet (B \ A) := hB.diff hA
  have heq : ν B = ν A + ν (B \ A) := by
    calc ν B = ν (A ∪ (B \ A)) := by rw [union_sdiff_cancel hAB]
      _ = ν A + ν (B \ A) := h.2 hA hdiff disjoint_sdiff_self_right
  linarith [hnonneg hdiff]

/-- Every nonnegative finitely additive set function is a Drewnowski submeasure. -/
theorem IsFinitelyAdditiveSetFun.isSubmeasure {ν : Set S → ℝ}
    (h : IsFinitelyAdditiveSetFun ν) (hnonneg : ∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A) :
    IsSubmeasure ν := ⟨h.1, hnonneg, h.isMonotoneSetFun hnonneg, h.isSubadditiveSetFun⟩

/-- A real-valued set function `ν` is σ-additive on measurable sets if `ν ∅ = 0` and
`HasSum (fun n ↦ ν (A n)) (ν (⋃ n, A n))` for every pairwise disjoint measurable sequence `A`. -/
def IsSigmaAdditiveSetFun (ν : Set S → ℝ) : Prop :=
  ν ∅ = 0 ∧ ∀ (A : ℕ → Set S), (∀ n, MeasurableSet (A n)) →
    Pairwise (Function.onFun Disjoint A) → HasSum (fun n ↦ ν (A n)) (ν (⋃ n, A n))

lemma isSigmaAdditiveSetFun_def (ν : Set S → ℝ) : IsSigmaAdditiveSetFun ν = (ν ∅ = 0 ∧
    ∀ (A : ℕ → Set S), (∀ n, MeasurableSet (A n)) → Pairwise (Function.onFun Disjoint A) →
      HasSum (fun n ↦ ν (A n)) (ν (⋃ n, A n))) := rfl

lemma isSigmaAdditiveSetFun_iff {ν : Set S → ℝ} : IsSigmaAdditiveSetFun ν ↔
    ν ∅ = 0 ∧ ∀ (A : ℕ → Set S), (∀ n, MeasurableSet (A n)) →
      Pairwise (Function.onFun Disjoint A) → HasSum (fun n ↦ ν (A n)) (ν (⋃ n, A n)) := Iff.rfl

/-- Every σ-additive set function is finitely additive. -/
theorem IsSigmaAdditiveSetFun.isFinitelyAdditiveSetFun {ν : Set S → ℝ}
    (h : IsSigmaAdditiveSetFun ν) : IsFinitelyAdditiveSetFun ν := by
  refine ⟨h.1, fun A B hA hB hAB ↦ ?_⟩
  let C : ℕ → Set S | 0 => A | 1 => B | _ + 2 => ∅
  have hC : ∀ n, MeasurableSet (C n) := by rintro (_ | _ | n) <;> simp [C, hA, hB]
  have hdisj : Pairwise (Function.onFun Disjoint C) := fun i j hij ↦ by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all [Function.onFun, C, hAB.symm]
  have hsum := h.2 C hC hdisj
  rw [show (⋃ n, C n) = A ∪ B from @two_pair_iUnion S A B] at hsum
  have hfin : HasSum (fun n ↦ ν (C n)) (∑ i ∈ ({0, 1} : Finset ℕ), ν (C i)) :=
    hasSum_sum_of_ne_finset_zero (by rintro (_ | _ | n) hn <;> simp_all [C, h.1])
  simpa [C] using hsum.unique hfin

/-- Every nonnegative σ-additive set function is σ-subadditive. -/
theorem IsSigmaAdditiveSetFun.isSigmaSubadditiveReal {ν : Set S → ℝ}
    (h : IsSigmaAdditiveSetFun ν) (hnonneg : ∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A) :
    IsSigmaSubadditiveReal ν := by
  rw [isSigmaSubadditiveReal_iff_real hnonneg]
  exact fun A hA hdisj _ ↦ (h.2 A hA hdisj).tsum_eq.symm.le

/-- Order-continuity for seminormed-group-valued set functions on measurable `A n ↘ ∅`. -/
def IsOrderContinuousSetFun {E : Type*} [SeminormedAddCommGroup E] (Φ : Set S → E) : Prop :=
  ∀ (A : ℕ → Set S), (∀ n, MeasurableSet (A n)) → Antitone A → (⋂ n, A n) = ∅ →
    Tendsto (fun n ↦ Φ (A n)) atTop (𝓝 0)

lemma isOrderContinuousSetFun_def {E : Type*} [SeminormedAddCommGroup E] (Φ : Set S → E) :
    IsOrderContinuousSetFun Φ = (∀ (A : ℕ → Set S), (∀ n, MeasurableSet (A n)) → Antitone A →
      (⋂ n, A n) = ∅ → Tendsto (fun n ↦ Φ (A n)) atTop (𝓝 0)) := rfl

lemma isOrderContinuousSetFun_iff {E : Type*} [SeminormedAddCommGroup E]
    {Φ : Set S → E} : IsOrderContinuousSetFun Φ ↔ ∀ (A : ℕ → Set S),
      (∀ n, MeasurableSet (A n)) → Antitone A → (⋂ n, A n) = ∅ →
      Tendsto (fun n ↦ Φ (A n)) atTop (𝓝 0) := Iff.rfl

/-- Order-continuity for `ℝ≥0∞`-valued set functions on measurable `A n ↘ ∅`. -/
def IsOrderContinuousENNReal (Φ : Set S → ℝ≥0∞) : Prop :=
  ∀ (A : ℕ → Set S), (∀ n, MeasurableSet (A n)) → Antitone A → (⋂ n, A n) = ∅ →
    Tendsto (fun n ↦ Φ (A n)) atTop (𝓝 0)

lemma isOrderContinuousENNReal_def (Φ : Set S → ℝ≥0∞) : IsOrderContinuousENNReal Φ =
    (∀ (A : ℕ → Set S), (∀ n, MeasurableSet (A n)) → Antitone A → (⋂ n, A n) = ∅ →
      Tendsto (fun n ↦ Φ (A n)) atTop (𝓝 0)) := rfl

lemma isOrderContinuousENNReal_iff {Φ : Set S → ℝ≥0∞} :
    IsOrderContinuousENNReal Φ ↔ ∀ (A : ℕ → Set S), (∀ n, MeasurableSet (A n)) → Antitone A →
      (⋂ n, A n) = ∅ → Tendsto (fun n ↦ Φ (A n)) atTop (𝓝 0) := Iff.rfl

/-- Exhaustivity for seminormed-group-valued set functions on disjoint measurable sequences. -/
def IsExhaustiveSetFun {E : Type*} [SeminormedAddCommGroup E] (Φ : Set S → E) : Prop :=
  ∀ (A : ℕ → Set S), (∀ n, MeasurableSet (A n)) → Pairwise (Function.onFun Disjoint A) →
    Tendsto (fun n ↦ Φ (A n)) atTop (𝓝 0)

lemma isExhaustiveSetFun_def {E : Type*} [SeminormedAddCommGroup E] (Φ : Set S → E) :
    IsExhaustiveSetFun Φ = (∀ (A : ℕ → Set S), (∀ n, MeasurableSet (A n)) →
      Pairwise (Function.onFun Disjoint A) → Tendsto (fun n ↦ Φ (A n)) atTop (𝓝 0)) := rfl

lemma isExhaustiveSetFun_iff {E : Type*} [SeminormedAddCommGroup E]
    {Φ : Set S → E} : IsExhaustiveSetFun Φ ↔ ∀ (A : ℕ → Set S),
      (∀ n, MeasurableSet (A n)) → Pairwise (Function.onFun Disjoint A) →
      Tendsto (fun n ↦ Φ (A n)) atTop (𝓝 0) := Iff.rfl

/-- Exhaustivity for `ℝ≥0∞`-valued set functions on disjoint measurable sequences. -/
def IsExhaustiveENNReal (Φ : Set S → ℝ≥0∞) : Prop :=
  ∀ (A : ℕ → Set S), (∀ n, MeasurableSet (A n)) → Pairwise (Function.onFun Disjoint A) →
    Tendsto (fun n ↦ Φ (A n)) atTop (𝓝 0)

lemma isExhaustiveENNReal_def (Φ : Set S → ℝ≥0∞) : IsExhaustiveENNReal Φ =
    (∀ (A : ℕ → Set S), (∀ n, MeasurableSet (A n)) →
      Pairwise (Function.onFun Disjoint A) → Tendsto (fun n ↦ Φ (A n)) atTop (𝓝 0)) := rfl

lemma isExhaustiveENNReal_iff {Φ : Set S → ℝ≥0∞} :
    IsExhaustiveENNReal Φ ↔ ∀ (A : ℕ → Set S), (∀ n, MeasurableSet (A n)) →
      Pairwise (Function.onFun Disjoint A) → Tendsto (fun n ↦ Φ (A n)) atTop (𝓝 0) := Iff.rfl

/-- Null-additivity of a real-valued set function: `ν (A ∪ B) = ν A` when `ν B = 0`. -/
def IsNullAdditiveSetFun (ν : Set S → ℝ) : Prop :=
  ∀ ⦃A B : Set S⦄, MeasurableSet A → MeasurableSet B → ν B = 0 → ν (A ∪ B) = ν A

lemma isNullAdditiveSetFun_def (ν : Set S → ℝ) : IsNullAdditiveSetFun ν =
    (∀ ⦃A B : Set S⦄, MeasurableSet A → MeasurableSet B → ν B = 0 → ν (A ∪ B) = ν A) := rfl

lemma isNullAdditiveSetFun_iff {ν : Set S → ℝ} : IsNullAdditiveSetFun ν ↔
    ∀ ⦃A B : Set S⦄, MeasurableSet A → MeasurableSet B → ν B = 0 → ν (A ∪ B) = ν A := Iff.rfl

/-- Every Drewnowski submeasure is null-additive. -/
theorem IsSubmeasure.isNullAdditiveSetFun {ν : Set S → ℝ} (h : IsSubmeasure ν) :
    IsNullAdditiveSetFun ν := fun _ _ hA hB hB0 ↦
  le_antisymm (by simpa [hB0] using h.union_le hA hB)
    (h.isMonotoneSetFun hA (hA.union hB) subset_union_left)

/-- Property (σ): countable unions of measurable `ν`-null sets are `ν`-null. -/
def HasPropertySigma (ν : Set S → ℝ) : Prop :=
  ∀ (E : ℕ → Set S), (∀ n, MeasurableSet (E n)) → (∀ n, ν (E n) = 0) → ν (⋃ n, E n) = 0

lemma hasPropertySigma_def (ν : Set S → ℝ) : HasPropertySigma ν = (∀ (E : ℕ → Set S),
    (∀ n, MeasurableSet (E n)) → (∀ n, ν (E n) = 0) → ν (⋃ n, E n) = 0) := rfl

lemma hasPropertySigma_iff {ν : Set S → ℝ} : HasPropertySigma ν ↔
    ∀ (E : ℕ → Set S), (∀ n, MeasurableSet (E n)) → (∀ n, ν (E n) = 0) →
      ν (⋃ n, E n) = 0 := Iff.rfl

/-- Every monotone nonnegative σ-subadditive set function satisfies property (σ). -/
theorem IsSigmaSubadditiveReal.hasPropertySigma {ν : Set S → ℝ}
    (h : IsSigmaSubadditiveReal ν) (hmono : IsMonotoneSetFun ν)
    (hnonneg : ∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A) : HasPropertySigma ν := fun E hE hE0 ↦
  le_antisymm (by simpa [hE0] using h.ofReal_iUnion_le hmono hE) (hnonneg (MeasurableSet.iUnion hE))

/-- Li–Yasuda's condition (E) for an `ℝ≥0∞`-valued set function `μ` on measurable sets. -/
def HasConditionE (μ : Set S → ℝ≥0∞) : Prop :=
  ∀ (B : ℕ → ℕ → Set S) (B_lim : ℕ → Set S),
    (∀ m n, MeasurableSet (B m n)) → (∀ m, Antitone (B m)) →
    (∀ m, (⋂ n, B m n) = B_lim m) → μ (⋃ m, B_lim m) = 0 →
    ∃ n_seq m_seq : ℕ → ℕ, StrictMono n_seq ∧ StrictMono m_seq ∧
      Tendsto (fun k ↦ μ {x : S | ∃ p, k ≤ p ∧ x ∈ B (m_seq p) (n_seq p)}) atTop (𝓝 0)

lemma hasConditionE_def (μ : Set S → ℝ≥0∞) : HasConditionE μ =
    (∀ (B : ℕ → ℕ → Set S) (B_lim : ℕ → Set S),
      (∀ m n, MeasurableSet (B m n)) → (∀ m, Antitone (B m)) →
      (∀ m, (⋂ n, B m n) = B_lim m) → μ (⋃ m, B_lim m) = 0 →
      ∃ n_seq m_seq : ℕ → ℕ, StrictMono n_seq ∧ StrictMono m_seq ∧
        Tendsto (fun k ↦ μ {x : S | ∃ p, k ≤ p ∧ x ∈ B (m_seq p) (n_seq p)}) atTop (𝓝 0)) := rfl

lemma hasConditionE_iff {μ : Set S → ℝ≥0∞} : HasConditionE μ ↔
    ∀ (B : ℕ → ℕ → Set S) (B_lim : ℕ → Set S),
      (∀ m n, MeasurableSet (B m n)) → (∀ m, Antitone (B m)) →
      (∀ m, (⋂ n, B m n) = B_lim m) → μ (⋃ m, B_lim m) = 0 →
      ∃ n_seq m_seq : ℕ → ℕ, StrictMono n_seq ∧ StrictMono m_seq ∧
        Tendsto (fun k ↦ μ {x : S | ∃ p, k ≤ p ∧ x ∈ B (m_seq p) (n_seq p)}) atTop (𝓝 0) :=
  Iff.rfl

/-- Li–Yasuda's condition (E) for a real-valued set function `ν` via `ENNReal.ofReal ∘ ν`. -/
def HasConditionEReal (ν : Set S → ℝ) : Prop := HasConditionE (fun A ↦ ENNReal.ofReal (ν A))

lemma hasConditionEReal_def (ν : Set S → ℝ) :
    HasConditionEReal ν = HasConditionE (fun A ↦ ENNReal.ofReal (ν A)) := rfl

@[simp, grind =] lemma hasConditionEReal_iff {ν : Set S → ℝ} :
    HasConditionEReal ν ↔ HasConditionE (fun A ↦ ENNReal.ofReal (ν A)) := Iff.rfl

/-- A predicate `P` holds `ν`-almost everywhere if its failure set lies in a measurable null set. -/
def AeSetFun (ν : Set S → ℝ) (P : S → Prop) : Prop :=
  ∃ E : Set S, MeasurableSet E ∧ ν E = 0 ∧ ∀ s ∈ Eᶜ, P s

lemma aeSetFun_def (ν : Set S → ℝ) (P : S → Prop) :
    AeSetFun ν P = (∃ E : Set S, MeasurableSet E ∧ ν E = 0 ∧ ∀ s ∈ Eᶜ, P s) := rfl

lemma aeSetFun_iff {ν : Set S → ℝ} {P : S → Prop} :
    AeSetFun ν P ↔ ∃ E : Set S, MeasurableSet E ∧ ν E = 0 ∧ ∀ s ∈ Eᶜ, P s := Iff.rfl

/-- A predicate `P` holds `μ`-almost everywhere for `μ : Set S → ℝ≥0∞`. -/
def AeENNReal (μ : Set S → ℝ≥0∞) (P : S → Prop) : Prop :=
  ∃ E : Set S, MeasurableSet E ∧ μ E = 0 ∧ ∀ s ∈ Eᶜ, P s

lemma aeENNReal_def (μ : Set S → ℝ≥0∞) (P : S → Prop) :
    AeENNReal μ P = (∃ E : Set S, MeasurableSet E ∧ μ E = 0 ∧ ∀ s ∈ Eᶜ, P s) := rfl

lemma aeENNReal_iff {μ : Set S → ℝ≥0∞} {P : S → Prop} :
    AeENNReal μ P ↔ ∃ E : Set S, MeasurableSet E ∧ μ E = 0 ∧ ∀ s ∈ Eᶜ, P s := Iff.rfl

/-- Equivalence of `AeSetFun ν P` and `AeENNReal (ENNReal.ofReal ∘ ν) P` when `ν` is nonnegative
on measurable sets. -/
theorem aeENNReal_ofReal_iff_aeSetFun {ν : Set S → ℝ}
    (hnonneg : ∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A) {P : S → Prop} :
    AeENNReal (fun A ↦ ENNReal.ofReal (ν A)) P ↔ AeSetFun ν P := by
  simp only [aeENNReal_iff, aeSetFun_iff, ENNReal.ofReal_eq_zero]
  exact exists_congr fun E ↦ and_congr_right fun hE ↦
    and_congr_left fun _ ↦ ⟨fun hle ↦ le_antisymm hle (hnonneg hE), fun h0 ↦ h0.le⟩

/-- A measurable set `A` is an atom of `ν` if `0 < ν A` and every measurable subset `B ⊆ A`
satisfies `ν B = 0` or `ν (A \ B) = 0`. -/
def IsSetFunAtom (ν : Set S → ℝ) (A : Set S) : Prop :=
  MeasurableSet A ∧ 0 < ν A ∧
    ∀ ⦃B : Set S⦄, MeasurableSet B → B ⊆ A → ν B = 0 ∨ ν (A \ B) = 0

lemma isSetFunAtom_def (ν : Set S → ℝ) (A : Set S) : IsSetFunAtom ν A =
    (MeasurableSet A ∧ 0 < ν A ∧
      ∀ ⦃B : Set S⦄, MeasurableSet B → B ⊆ A → ν B = 0 ∨ ν (A \ B) = 0) := rfl

lemma isSetFunAtom_iff {ν : Set S → ℝ} {A : Set S} : IsSetFunAtom ν A ↔
    MeasurableSet A ∧ 0 < ν A ∧
      ∀ ⦃B : Set S⦄, MeasurableSet B → B ⊆ A → ν B = 0 ∨ ν (A \ B) = 0 := Iff.rfl

end CorePredicates

section RegularBorel

/-- A real-valued (intended nonnegative) set function `ν` on a topological measurable space is
Borel regular if every measurable `A` can be sandwiched between a compact `K ⊆ A` and open
`D ⊇ A` with `ν (D \ K) < ε`. -/
def IsRegularBorelSetFun {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (ν : Set S → ℝ) : Prop :=
  ∀ ⦃A : Set S⦄, MeasurableSet A → ∀ ε : ℝ, 0 < ε →
    ∃ K D : Set S, IsCompact K ∧ IsOpen D ∧ K ⊆ A ∧ A ⊆ D ∧ ν (D \ K) < ε

lemma isRegularBorelSetFun_def {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (ν : Set S → ℝ) : IsRegularBorelSetFun ν = (∀ ⦃A : Set S⦄, MeasurableSet A → ∀ ε : ℝ,
      0 < ε → ∃ K D : Set S, IsCompact K ∧ IsOpen D ∧ K ⊆ A ∧ A ⊆ D ∧ ν (D \ K) < ε) := rfl

lemma isRegularBorelSetFun_iff {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {ν : Set S → ℝ} : IsRegularBorelSetFun ν ↔ ∀ ⦃A : Set S⦄, MeasurableSet A → ∀ ε : ℝ,
      0 < ε → ∃ K D : Set S, IsCompact K ∧ IsOpen D ∧ K ⊆ A ∧ A ⊆ D ∧ ν (D \ K) < ε := Iff.rfl

end RegularBorel

/-! ### 2. Total Variation, Semivariation, and Induced Variation Measure -/

section VariationDefs

variable {S : Type*} [MeasurableSpace S]

/-- The total variation `setVariation Φ A` of a normed-space-valued set function `Φ` on `A ⊆ S`,
defined as the supremum in `ℝ≥0∞` of `∑ B ∈ P, ENNReal.ofReal ‖Φ B‖` over finite pairwise
disjoint families `P` of measurable subsets of `A`. -/
noncomputable def setVariation {E : Type*} [Norm E] (Φ : Set S → E) (A : Set S) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ P : Finset (Set S), (∀ B ∈ P, MeasurableSet B ∧ B ⊆ A) ∧
    (P : Set (Set S)).PairwiseDisjoint id ∧ r = ∑ B ∈ P, ENNReal.ofReal ‖Φ B‖}

lemma setVariation_def {E : Type*} [Norm E] (Φ : Set S → E) (A : Set S) :
    setVariation Φ A = sSup {r : ℝ≥0∞ | ∃ P : Finset (Set S),
      (∀ B ∈ P, MeasurableSet B ∧ B ⊆ A) ∧
      (P : Set (Set S)).PairwiseDisjoint id ∧ r = ∑ B ∈ P, ENNReal.ofReal ‖Φ B‖} := rfl

/-- A set function `Φ` has finite total variation on `S` if `setVariation Φ Set.univ < ⊤`. -/
def HasFiniteSetVariation {E : Type*} [Norm E] (Φ : Set S → E) : Prop :=
  setVariation Φ Set.univ < ⊤

lemma hasFiniteSetVariation_def {E : Type*} [Norm E] (Φ : Set S → E) :
    HasFiniteSetVariation Φ = (setVariation Φ Set.univ < ⊤) := rfl

@[simp, grind =] lemma hasFiniteSetVariation_iff {E : Type*} [Norm E] {Φ : Set S → E} :
    HasFiniteSetVariation Φ ↔ setVariation Φ Set.univ < ⊤ := Iff.rfl

/-- The measurable-cover outer variation `setSemivariation Φ A` of `Φ` on `A ⊆ S`, defined as
the infimum of `setVariation Φ B` over measurable supersets `B ⊇ A` (note: this is the
measurable-cover outer variation, satisfying `setVariation Φ A ≤ setSemivariation Φ A`, rather
than the classical vector-measure semivariation). -/
noncomputable def setSemivariation {E : Type*} [Norm E] (Φ : Set S → E) (A : Set S) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ B : Set S, MeasurableSet B ∧ A ⊆ B ∧ r = setVariation Φ B}

lemma setSemivariation_def {E : Type*} [Norm E] (Φ : Set S → E) (A : Set S) :
    setSemivariation Φ A =
      sInf {r : ℝ≥0∞ | ∃ B : Set S, MeasurableSet B ∧ A ⊆ B ∧ r = setVariation Φ B} := rfl

end VariationDefs

section VariationBasic

variable {S E : Type*} [MeasurableSpace S] [Norm E]

/-- Any finite pairwise disjoint family `P` of measurable subsets of `A` bounds `setVariation Φ A`
from below. -/
theorem sum_set_ofReal_norm_le_setVariation {Φ : Set S → E} {A : Set S}
    {P : Finset (Set S)} (hP : ∀ B ∈ P, MeasurableSet B ∧ B ⊆ A)
    (hdisj : (P : Set (Set S)).PairwiseDisjoint id) :
    ∑ B ∈ P, ENNReal.ofReal ‖Φ B‖ ≤ setVariation Φ A := le_sSup ⟨P, hP, hdisj, rfl⟩

/-- Any indexed finite pairwise disjoint family of measurable subsets of `A` satisfies
`∑ i ∈ I, ENNReal.ofReal ‖Φ (B i)‖ ≤ setVariation Φ A` provided `‖Φ ∅‖ ≤ 0`. -/
theorem sum_ofReal_norm_le_setVariation {ι : Type*} {Φ : Set S → E} (h0 : ‖Φ ∅‖ ≤ 0)
    {A : Set S} (I : Finset ι) {B : ι → Set S}
    (hmeas : ∀ i ∈ I, MeasurableSet (B i)) (hsub : ∀ i ∈ I, B i ⊆ A)
    (hdisj : (I : Set ι).PairwiseDisjoint B) :
    ∑ i ∈ I, ENNReal.ofReal ‖Φ (B i)‖ ≤ setVariation Φ A := by
  classical
  let I' := I.filter fun i ↦ (B i).Nonempty
  have hzero : ∀ i ∈ I, i ∉ I' → ENNReal.ofReal ‖Φ (B i)‖ = 0 := fun i hi hi' ↦ by
    rw [not_nonempty_iff_eq_empty.mp fun hne ↦ hi' (Finset.mem_filter.mpr ⟨hi, hne⟩)]
    exact ENNReal.ofReal_eq_zero.mpr h0
  have hinj : Set.InjOn B I' := fun i hi j hj hij ↦ by
    by_contra hne; rcases Finset.mem_filter.mp hi with ⟨hiI, x, hx⟩
    exact (hdisj hiI (Finset.mem_filter.mp hj).1 hne).le_bot ⟨hx, hij ▸ hx⟩
  let P : Finset (Set S) := I'.image B
  have hP_sub : ∀ C ∈ P, MeasurableSet C ∧ C ⊆ A := fun C hC ↦ by
    rcases Finset.mem_image.mp hC with ⟨i, hi', rfl⟩
    have hiI := (Finset.mem_filter.mp hi').1; exact ⟨hmeas i hiI, hsub i hiI⟩
  have hP_disj : (P : Set (Set S)).PairwiseDisjoint id := fun C₁ hC₁ C₂ hC₂ hne ↦ by
    rcases Finset.mem_image.mp hC₁ with ⟨i, hi', rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨j, hj', rfl⟩
    exact hdisj (Finset.mem_filter.mp hi').1 (Finset.mem_filter.mp hj').1
      (fun h ↦ hne (congrArg B h))
  calc ∑ i ∈ I, ENNReal.ofReal ‖Φ (B i)‖
      = ∑ i ∈ I', ENNReal.ofReal ‖Φ (B i)‖ :=
        (Finset.sum_subset (Finset.filter_subset _ I) hzero).symm
    _ = ∑ C ∈ P, ENNReal.ofReal ‖Φ C‖ :=
        (Finset.sum_image (f := fun C ↦ ENNReal.ofReal ‖Φ C‖) hinj).symm
    _ ≤ setVariation Φ A := sum_set_ofReal_norm_le_setVariation hP_sub hP_disj

/-- Countable disjoint measurable subsets of `A` satisfy
`∑' n, ENNReal.ofReal ‖Φ (B n)‖ ≤ setVariation Φ A` when `‖Φ ∅‖ ≤ 0`. -/
theorem tsum_ofReal_norm_le_setVariation {Φ : Set S → E} (h0 : ‖Φ ∅‖ ≤ 0) {A : Set S}
    {B : ℕ → Set S} (hmeas : ∀ n, MeasurableSet (B n)) (hsub : ∀ n, B n ⊆ A)
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    ∑' n, ENNReal.ofReal ‖Φ (B n)‖ ≤ setVariation Φ A :=
  CompleteLattice.summable.tsum_le_of_sum_le fun I ↦ sum_ofReal_norm_le_setVariation h0 I
    (fun i _ ↦ hmeas i) (fun i _ ↦ hsub i) (fun _ _ _ _ hij ↦ hdisj hij)

/-- The norm of `Φ A` on a measurable set `A` is bounded above by `setVariation Φ A`. -/
theorem ofReal_norm_le_setVariation {Φ : Set S → E} {A : Set S} (hA : MeasurableSet A) :
    ENNReal.ofReal ‖Φ A‖ ≤ setVariation Φ A := by
  simpa using sum_set_ofReal_norm_le_setVariation (Φ := Φ) (A := A) (P := {A})
    (by simp [hA]) (by simp)

/-- On the empty set, `setVariation Φ ∅ = 0` when `‖Φ ∅‖ ≤ 0`. -/
@[simp] theorem setVariation_empty {Φ : Set S → E} (h0 : ‖Φ ∅‖ ≤ 0) : setVariation Φ ∅ = 0 := by
  rw [← nonpos_iff_eq_zero, setVariation_def]; refine sSup_le ?_; rintro r ⟨P, hP, -, rfl⟩
  suffices ∑ B ∈ P, ENNReal.ofReal ‖Φ B‖ = 0 by simp [this]
  refine Finset.sum_eq_zero fun B hB ↦ ?_
  rw [subset_empty_iff.mp (hP B hB).2]; exact ENNReal.ofReal_eq_zero.mpr h0

/-- Total variation `setVariation Φ` is monotone with respect to set inclusion on `Set S`. -/
theorem setVariation_mono {Φ : Set S → E} {A₁ A₂ : Set S} (h : A₁ ⊆ A₂) :
    setVariation Φ A₁ ≤ setVariation Φ A₂ := by
  rw [setVariation_def, setVariation_def]; refine sSup_le_sSup ?_
  rintro r ⟨P, hP, hdisj, rfl⟩
  exact ⟨P, fun B hB ↦ ⟨(hP B hB).1, (hP B hB).2.trans h⟩, hdisj, rfl⟩

/-- If `Φ` has finite variation on `Set.univ`, then `setVariation Φ A < ⊤` for every `A`. -/
theorem HasFiniteSetVariation.lt_top {Φ : Set S → E} (h : HasFiniteSetVariation Φ) (A : Set S) :
    setVariation Φ A < ⊤ := (setVariation_mono (subset_univ A)).trans_lt h

/-- Semivariation `setSemivariation Φ` is monotone with respect to set inclusion on `Set S`. -/
theorem setSemivariation_mono {Φ : Set S → E} {A₁ A₂ : Set S} (h : A₁ ⊆ A₂) :
    setSemivariation Φ A₁ ≤ setSemivariation Φ A₂ := by
  rw [setSemivariation_def, setSemivariation_def]; refine sInf_le_sInf ?_
  rintro r ⟨B, hB, hA₂B, rfl⟩; exact ⟨B, hB, h.trans hA₂B, rfl⟩

/-- For every subset `A ⊆ S`, `setVariation Φ A ≤ setSemivariation Φ A`. -/
theorem setVariation_le_setSemivariation (Φ : Set S → E) (A : Set S) :
    setVariation Φ A ≤ setSemivariation Φ A := by
  rw [setSemivariation_def]; refine le_sInf ?_
  rintro r ⟨B, -, hAB, rfl⟩; exact setVariation_mono hAB

/-- On measurable sets, `setSemivariation Φ A` coincides with `setVariation Φ A`. -/
@[simp] theorem setSemivariation_eq_setVariation {Φ : Set S → E} {A : Set S}
    (hA : MeasurableSet A) : setSemivariation Φ A = setVariation Φ A :=
  le_antisymm (sInf_le ⟨A, hA, Subset.rfl, rfl⟩) (setVariation_le_setSemivariation Φ A)

/-- Semivariation of the empty set is zero whenever `‖Φ ∅‖ ≤ 0`. -/
theorem setSemivariation_empty {Φ : Set S → E} (h0 : ‖Φ ∅‖ ≤ 0) :
    setSemivariation Φ ∅ = 0 := by
  rw [setSemivariation_eq_setVariation MeasurableSet.empty, setVariation_empty h0]

/-- Binary super-additivity of `setVariation Φ` on disjoint subsets when `‖Φ ∅‖ ≤ 0`. -/
theorem setVariation_add_le {Φ : Set S → E} (h0 : ‖Φ ∅‖ ≤ 0) {A₁ A₂ : Set S}
    (hdisj : Disjoint A₁ A₂) :
    setVariation Φ A₁ + setVariation Φ A₂ ≤ setVariation Φ (A₁ ∪ A₂) := by
  classical
  have h0_enn : ENNReal.ofReal ‖Φ ∅‖ = 0 := ENNReal.ofReal_eq_zero.mpr h0
  have hsum_le : ∀ {P₁ P₂ : Finset (Set S)},
      (∀ B ∈ P₁, MeasurableSet B ∧ B ⊆ A₁) → (P₁ : Set (Set S)).PairwiseDisjoint id →
      (∀ B ∈ P₂, MeasurableSet B ∧ B ⊆ A₂) → (P₂ : Set (Set S)).PairwiseDisjoint id →
      (∑ B ∈ P₁, ENNReal.ofReal ‖Φ B‖) + (∑ B ∈ P₂, ENNReal.ofReal ‖Φ B‖) ≤
        setVariation Φ (A₁ ∪ A₂) := fun {P₁ P₂} hP₁ hd₁ hP₂ hd₂ ↦ by
    let Q₁ := P₁.erase ∅; let Q₂ := P₂.erase ∅
    have hQ_disj : Disjoint Q₁ Q₂ := Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ by
      rcases nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hB₁) with ⟨x, hx⟩
      exact hdisj.le_bot ⟨(hP₁ B (Finset.mem_of_mem_erase hB₁)).2 hx,
        (hP₂ B (Finset.mem_of_mem_erase hB₂)).2 hx⟩
    have hU_sub : ∀ B ∈ Q₁ ∪ Q₂, MeasurableSet B ∧ B ⊆ A₁ ∪ A₂ := fun B hB ↦ by
      rcases Finset.mem_union.mp hB with hB₁ | hB₂
      · exact ⟨(hP₁ B (Finset.mem_of_mem_erase hB₁)).1,
          (hP₁ B (Finset.mem_of_mem_erase hB₁)).2.trans subset_union_left⟩
      · exact ⟨(hP₂ B (Finset.mem_of_mem_erase hB₂)).1,
          (hP₂ B (Finset.mem_of_mem_erase hB₂)).2.trans subset_union_right⟩
    have hU_disj : ((Q₁ ∪ Q₂ : Finset (Set S)) : Set (Set S)).PairwiseDisjoint id := by
      intro B₁ hB₁ B₂ hB₂ hne; rw [Finset.coe_union] at hB₁ hB₂
      rcases hB₁ with h₁ | h₁ <;> rcases hB₂ with h₂ | h₂
      · exact hd₁ (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂) hne
      · exact hdisj.mono (hP₁ B₁ (Finset.mem_of_mem_erase h₁)).2
          (hP₂ B₂ (Finset.mem_of_mem_erase h₂)).2
      · exact hdisj.symm.mono (hP₂ B₁ (Finset.mem_of_mem_erase h₁)).2
          (hP₁ B₂ (Finset.mem_of_mem_erase h₂)).2
      · exact hd₂ (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂) hne
    rw [← Finset.sum_erase P₁ h0_enn, ← Finset.sum_erase P₂ h0_enn, ← Finset.sum_union hQ_disj]
    exact sum_set_ofReal_norm_le_setVariation hU_sub hU_disj
  have hne₁ : {r : ℝ≥0∞ | ∃ P : Finset (Set S), (∀ B ∈ P, MeasurableSet B ∧ B ⊆ A₁) ∧
      (P : Set (Set S)).PairwiseDisjoint id ∧
      r = ∑ B ∈ P, ENNReal.ofReal ‖Φ B‖}.Nonempty := ⟨0, ∅, by simp⟩
  have hne₂ : {r : ℝ≥0∞ | ∃ P : Finset (Set S), (∀ B ∈ P, MeasurableSet B ∧ B ⊆ A₂) ∧
      (P : Set (Set S)).PairwiseDisjoint id ∧
      r = ∑ B ∈ P, ENNReal.ofReal ‖Φ B‖}.Nonempty := ⟨0, ∅, by simp⟩
  rw [setVariation_def Φ A₁, ENNReal.sSup_add hne₁]
  refine iSup₂_le ?_; rintro r₁ ⟨P₁, hP₁, hd₁, rfl⟩
  rw [setVariation_def Φ A₂, ENNReal.add_sSup hne₂]
  refine iSup₂_le ?_; rintro r₂ ⟨P₂, hP₂, hd₂, rfl⟩
  exact hsum_le hP₁ hd₁ hP₂ hd₂

/-- Finite super-additivity of `setVariation Φ` over a pairwise disjoint `Finset` family. -/
theorem sum_setVariation_le_biUnion {ι : Type*} {Φ : Set S → E} (h0 : ‖Φ ∅‖ ≤ 0)
    (I : Finset ι) {A : ι → Set S} (hdisj : (I : Set ι).PairwiseDisjoint A) :
    ∑ i ∈ I, setVariation Φ (A i) ≤ setVariation Φ (⋃ i ∈ I, A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [setVariation_empty h0]
  | @insert j s hj ih =>
    have hdisj_j : Disjoint (A j) (⋃ i ∈ s, A i) := disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj (Finset.mem_insert_self j s) (Finset.mem_insert_of_mem hi)
        (ne_of_mem_of_not_mem hi hj).symm
    rw [Finset.sum_insert hj, Finset.set_biUnion_insert]
    exact (add_le_add le_rfl (ih (hdisj.subset (Finset.subset_insert j s)))).trans
      (setVariation_add_le h0 hdisj_j)

/-- Countable super-additivity of `setVariation Φ` over a pairwise disjoint `ℕ`-indexed family. -/
theorem tsum_setVariation_le_iUnion {Φ : Set S → E} (h0 : ‖Φ ∅‖ ≤ 0)
    {A : ℕ → Set S} (hdisj : Pairwise (Function.onFun Disjoint A)) :
    ∑' i, setVariation Φ (A i) ≤ setVariation Φ (⋃ i, A i) :=
  CompleteLattice.summable.tsum_le_of_sum_le fun I ↦
    (sum_setVariation_le_biUnion h0 I (fun _ _ _ _ hij ↦ hdisj hij)).trans
      (setVariation_mono (iUnion₂_subset fun i _ ↦ subset_iUnion A i))

/-- If `Φ` has finite variation and `‖Φ ∅‖ ≤ 0`, then `setVariation Φ` is exhaustive on pairwise
disjoint measurable families. -/
theorem HasFiniteSetVariation.isExhaustiveENNReal_setVariation {Φ : Set S → E}
    (hfin : HasFiniteSetVariation Φ) (h0 : ‖Φ ∅‖ ≤ 0) : IsExhaustiveENNReal (setVariation Φ) := by
  intro A _ hdisj
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top <|
    (((tsum_setVariation_le_iUnion h0 hdisj).trans
      (setVariation_mono (subset_univ _))).trans_lt hfin).ne

end VariationBasic

section VariationExhaustiveNormed

variable {S E : Type*} [MeasurableSpace S] [SeminormedAddCommGroup E]

private lemma tendsto_zero_of_ennreal_bound {f : ℕ → E}
    (h : Tendsto (fun n ↦ ENNReal.ofReal ‖f n‖) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have htend_nn : Tendsto (fun n ↦ (‖f n‖₊ : ℝ≥0∞)) atTop (𝓝 ((0 : ℝ≥0) : ℝ≥0∞)) :=
    h.congr fun n ↦ by rw [ofReal_norm, eNorm_eq_nnNorm]
  exact NNReal.tendsto_coe.mpr (ENNReal.tendsto_coe.mp htend_nn)

/-- Any normed-group-valued set function `Φ` of finite variation with `Φ ∅ = 0` is exhaustive. -/
theorem HasFiniteSetVariation.isExhaustiveSetFun {Φ : Set S → E}
    (hfin : HasFiniteSetVariation Φ) (h0 : Φ ∅ = 0) : IsExhaustiveSetFun Φ := fun A hA hdisj ↦
  tendsto_zero_of_ennreal_bound <| tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hfin.isExhaustiveENNReal_setVariation (by simp [h0]) A hA hdisj)
    (fun _ ↦ bot_le) (fun n ↦ ofReal_norm_le_setVariation (hA n))

end VariationExhaustiveNormed

section RealVariationAdditivity

variable {S : Type*} [MeasurableSpace S]

/-- For a finitely additive real-valued set function `ν` that is nonnegative on measurable sets,
`setVariation ν A = ENNReal.ofReal (ν A)` for every measurable set `A`. -/
theorem IsFinitelyAdditiveSetFun.setVariation_eq_ofReal {ν : Set S → ℝ}
    (h : IsFinitelyAdditiveSetFun ν) (hnonneg : ∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A)
    {A : Set S} (hA : MeasurableSet A) : setVariation ν A = ENNReal.ofReal (ν A) := by
  apply le_antisymm
  · rw [setVariation_def]; refine sSup_le ?_; rintro r ⟨P, hP, hdisj, rfl⟩
    have hnorm : ∀ B ∈ P, ENNReal.ofReal ‖ν B‖ = ENNReal.ofReal (ν B) := fun B hB ↦ by
      rw [Real.norm_of_nonneg (hnonneg (hP B hB).1)]
    rw [Finset.sum_congr rfl hnorm,
      ← ENNReal.ofReal_sum_of_nonneg (fun B hB ↦ hnonneg (hP B hB).1),
      ← h.biUnion_finset_eq P (fun B hB ↦ (hP B hB).1) hdisj]
    exact ENNReal.ofReal_le_ofReal <| (h.isMonotoneSetFun hnonneg)
      (P.measurableSet_biUnion fun B hB ↦ (hP B hB).1) hA (iUnion₂_subset fun B hB ↦ (hP B hB).2)
  · simpa [Real.norm_of_nonneg (hnonneg hA)] using ofReal_norm_le_setVariation (Φ := ν) hA

/-- If `ν` is monotone and nonnegative on measurable sets with `ν E = 0` (`MeasurableSet E`),
then `setVariation ν E = 0`. -/
theorem IsMonotoneSetFun.setVariation_eq_zero {ν : Set S → ℝ} (hmono : IsMonotoneSetFun ν)
    (hnonneg : ∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A) {E : Set S} (hE : MeasurableSet E)
    (hE0 : ν E = 0) : setVariation ν E = 0 := by
  rw [← nonpos_iff_eq_zero, setVariation_def]; refine sSup_le ?_; rintro r ⟨P, hP, -, rfl⟩
  suffices ∑ B ∈ P, ENNReal.ofReal ‖ν B‖ = 0 from this.le
  refine Finset.sum_eq_zero fun B hB ↦ ?_
  have hB0 : ν B = 0 := le_antisymm
    ((hmono (hP B hB).1 hE (hP B hB).2).trans_eq hE0) (hnonneg (hP B hB).1)
  simp [hB0]

/-- If `ν` is monotone and nonnegative on measurable sets with `ν E = 0` (`MeasurableSet E`),
then `setSemivariation ν E = 0`. -/
theorem IsMonotoneSetFun.setSemivariation_eq_zero {ν : Set S → ℝ} (hmono : IsMonotoneSetFun ν)
    (hnonneg : ∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A) {E : Set S} (hE : MeasurableSet E)
    (hE0 : ν E = 0) : setSemivariation ν E = 0 := by
  rw [setSemivariation_eq_setVariation hE]; exact hmono.setVariation_eq_zero hnonneg hE hE0

/-- If `ν` is finitely subadditive and nonnegative on measurable sets with `ν ∅ = 0`, then
`setVariation ν` is finitely additive on disjoint measurable sets. -/
theorem IsSubadditiveSetFun.setVariation_union {ν : Set S → ℝ}
    (hsub : IsSubadditiveSetFun ν) (h0 : ν ∅ = 0)
    (hnonneg : ∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A) {A₁ A₂ : Set S}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hdisj : Disjoint A₁ A₂) :
    setVariation ν (A₁ ∪ A₂) = setVariation ν A₁ + setVariation ν A₂ := by
  apply le_antisymm _ (setVariation_add_le (by simp [h0]) hdisj)
  rw [setVariation_def]; refine sSup_le ?_; rintro r ⟨P, hP, hd, rfl⟩
  have hsplit : ∀ B ∈ P, ENNReal.ofReal ‖ν B‖ ≤
      ENNReal.ofReal ‖ν (B ∩ A₁)‖ + ENNReal.ofReal ‖ν (B ∩ A₂)‖ := fun B hB ↦ by
    have hBm := (hP B hB).1; have hB₁m := hBm.inter hA₁; have hB₂m := hBm.inter hA₂
    have hBeq : ν B = ν ((B ∩ A₁) ∪ (B ∩ A₂)) :=
      congrArg ν (by rw [← inter_union_distrib_left, inter_eq_left.mpr (hP B hB).2])
    rw [Real.norm_of_nonneg (hnonneg hBm), Real.norm_of_nonneg (hnonneg hB₁m),
      Real.norm_of_nonneg (hnonneg hB₂m), ← ENNReal.ofReal_add (hnonneg hB₁m) (hnonneg hB₂m), hBeq]
    exact ENNReal.ofReal_le_ofReal
      (hsub hB₁m hB₂m (hdisj.mono inter_subset_right inter_subset_right))
  have hsum_part : ∀ C, MeasurableSet C → ∑ B ∈ P, ENNReal.ofReal ‖ν (B ∩ C)‖ ≤ setVariation ν C :=
    fun C hC ↦ sum_ofReal_norm_le_setVariation (by simp [h0]) P
      (fun B hB ↦ (hP B hB).1.inter hC) (fun _ _ ↦ inter_subset_right)
      (fun B₁ h₁ B₂ h₂ hne ↦ (hd h₁ h₂ hne).mono inter_subset_left inter_subset_left)
  calc ∑ B ∈ P, ENNReal.ofReal ‖ν B‖
      ≤ ∑ B ∈ P, (ENNReal.ofReal ‖ν (B ∩ A₁)‖ + ENNReal.ofReal ‖ν (B ∩ A₂)‖) :=
        Finset.sum_le_sum hsplit
    _ = (∑ B ∈ P, ENNReal.ofReal ‖ν (B ∩ A₁)‖) + (∑ B ∈ P, ENNReal.ofReal ‖ν (B ∩ A₂)‖) :=
        Finset.sum_add_distrib
    _ ≤ setVariation ν A₁ + setVariation ν A₂ := add_le_add (hsum_part A₁ hA₁) (hsum_part A₂ hA₂)

/-- If `ν` is σ-subadditive and nonnegative on measurable sets with `ν ∅ = 0`, then
`setVariation ν` is countably additive on pairwise disjoint measurable sequences. -/
theorem IsSigmaSubadditiveReal.setVariation_iUnion {ν : Set S → ℝ}
    (hsub : IsSigmaSubadditiveReal ν) (h0 : ν ∅ = 0)
    (hnonneg : ∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A)
    {A : ℕ → Set S} (hA : ∀ n, MeasurableSet (A n))
    (hdisj : Pairwise (Function.onFun Disjoint A)) :
    setVariation ν (⋃ n, A n) = ∑' n, setVariation ν (A n) := by
  have h0_norm : ‖ν ∅‖ ≤ 0 := by simp [h0]
  apply le_antisymm _ (tsum_setVariation_le_iUnion h0_norm hdisj)
  rw [setVariation_def]; refine sSup_le ?_; rintro r ⟨P, hP, hd, rfl⟩
  have hsplit : ∀ B ∈ P, ENNReal.ofReal ‖ν B‖ ≤ ∑' n, ENNReal.ofReal ‖ν (B ∩ A n)‖ := fun B hB ↦ by
    have hBm := (hP B hB).1
    have hBeq : ν B = ν (⋃ n, B ∩ A n) :=
      congrArg ν (by rw [← inter_iUnion, inter_eq_left.mpr (hP B hB).2])
    rw [Real.norm_of_nonneg (hnonneg hBm)]
    simp_rw [fun n ↦ Real.norm_of_nonneg (hnonneg (hBm.inter (hA n)))]
    rw [hBeq]; exact hsub (fun n ↦ B ∩ A n) (fun n ↦ hBm.inter (hA n))
      (fun i j hij ↦ (hdisj hij).mono inter_subset_right inter_subset_right)
  have hsum_n : ∀ n, ∑ B ∈ P, ENNReal.ofReal ‖ν (B ∩ A n)‖ ≤ setVariation ν (A n) := fun n ↦
    sum_ofReal_norm_le_setVariation h0_norm P (fun B hB ↦ (hP B hB).1.inter (hA n))
      (fun _ _ ↦ inter_subset_right)
      (fun B₁ h₁ B₂ h₂ hne ↦ (hd h₁ h₂ hne).mono inter_subset_left inter_subset_left)
  calc ∑ B ∈ P, ENNReal.ofReal ‖ν B‖
      ≤ ∑ B ∈ P, ∑' n, ENNReal.ofReal ‖ν (B ∩ A n)‖ := Finset.sum_le_sum hsplit
    _ = ∑' n, ∑ B ∈ P, ENNReal.ofReal ‖ν (B ∩ A n)‖ :=
        (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
    _ ≤ ∑' n, setVariation ν (A n) := tsum_le_tsum hsum_n

/-- The canonical `Measure S` constructed from `setVariation ν` when `ν` is σ-subadditive and
nonnegative on measurable sets with `ν ∅ = 0`. -/
noncomputable def variationMeasure (ν : Set S → ℝ) (hsub : IsSigmaSubadditiveReal ν)
    (h0 : ν ∅ = 0) (hnonneg : ∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A) : Measure S :=
  Measure.ofMeasurable (fun A _ ↦ setVariation ν A) (setVariation_empty (by simp [h0]))
    (fun _ hA hdisj ↦ hsub.setVariation_iUnion h0 hnonneg hA hdisj)

lemma variationMeasure_def (ν : Set S → ℝ) (hsub : IsSigmaSubadditiveReal ν)
    (h0 : ν ∅ = 0) (hnonneg : ∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A) :
    variationMeasure ν hsub h0 hnonneg = Measure.ofMeasurable (fun A _ ↦ setVariation ν A)
      (setVariation_empty (by simp [h0]))
      (fun _ hA hdisj ↦ hsub.setVariation_iUnion h0 hnonneg hA hdisj) := rfl

/-- On measurable sets, `variationMeasure ν` agrees with `setVariation ν`. -/
@[simp, grind =] theorem variationMeasure_apply {ν : Set S → ℝ}
    (hsub : IsSigmaSubadditiveReal ν) (h0 : ν ∅ = 0)
    (hnonneg : ∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A) {A : Set S} (hA : MeasurableSet A) :
    variationMeasure ν hsub h0 hnonneg A = setVariation ν A := Measure.ofMeasurable_apply A hA

/-- For every subset `A ⊆ S`, `variationMeasure ν` coincides with `setSemivariation ν`. -/
@[simp] theorem variationMeasure_eq_setSemivariation {ν : Set S → ℝ}
    (hsub : IsSigmaSubadditiveReal ν) (h0 : ν ∅ = 0)
    (hnonneg : ∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A) (A : Set S) :
    variationMeasure ν hsub h0 hnonneg A = setSemivariation ν A := by
  let μ := variationMeasure ν hsub h0 hnonneg
  apply le_antisymm
  · rw [setSemivariation_def]; refine le_sInf ?_; rintro r ⟨B, hB, hAB, rfl⟩
    exact (measure_mono hAB).trans_eq (variationMeasure_apply hsub h0 hnonneg hB)
  · rw [measure_eq_iInf]; refine le_iInf₂ fun B hAB ↦ le_iInf fun hB ↦ ?_
    rw [variationMeasure_apply hsub h0 hnonneg hB]; exact sInf_le ⟨B, hB, hAB, rfl⟩

end RealVariationAdditivity

section VariationSublinearity

variable {S E : Type*} [MeasurableSpace S] [SeminormedAddCommGroup E]

/-- Triangle inequality for `setVariation` under pointwise addition. -/
theorem setVariation_add_fun_le (Φ₁ Φ₂ : Set S → E) (A : Set S) :
    setVariation (fun B ↦ Φ₁ B + Φ₂ B) A ≤ setVariation Φ₁ A + setVariation Φ₂ A := by
  rw [setVariation_def]; refine sSup_le ?_; rintro r ⟨P, hP, hd, rfl⟩
  calc ∑ B ∈ P, ENNReal.ofReal ‖Φ₁ B + Φ₂ B‖
      ≤ ∑ B ∈ P, (ENNReal.ofReal ‖Φ₁ B‖ + ENNReal.ofReal ‖Φ₂ B‖) := Finset.sum_le_sum fun B _ ↦ by
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
    _ = (∑ B ∈ P, ENNReal.ofReal ‖Φ₁ B‖) + (∑ B ∈ P, ENNReal.ofReal ‖Φ₂ B‖) :=
        Finset.sum_add_distrib
    _ ≤ setVariation Φ₁ A + setVariation Φ₂ A := add_le_add
        (sum_set_ofReal_norm_le_setVariation hP hd) (sum_set_ofReal_norm_le_setVariation hP hd)

/-- Negation invariance of `setVariation`. -/
@[simp] theorem setVariation_neg_fun (Φ : Set S → E) (A : Set S) :
    setVariation (fun B ↦ -Φ B) A = setVariation Φ A := by simp [setVariation_def]

/-- Triangle inequality for `setVariation` under pointwise subtraction. -/
theorem setVariation_sub_fun_le (Φ₁ Φ₂ : Set S → E) (A : Set S) :
    setVariation (fun B ↦ Φ₁ B - Φ₂ B) A ≤ setVariation Φ₁ A + setVariation Φ₂ A := by
  simpa [sub_eq_add_neg, setVariation_neg_fun] using setVariation_add_fun_le Φ₁ (fun B ↦ -Φ₂ B) A

/-- Positive homogeneity of `setVariation` under real scalar multiplication. -/
theorem setVariation_smul_fun [NormedSpace ℝ E] (c : ℝ) (Φ : Set S → E) (A : Set S) :
    setVariation (fun B ↦ c • Φ B) A = ENNReal.ofReal |c| * setVariation Φ A := by
  rw [setVariation_def, setVariation_def, ENNReal.mul_sSup]
  have hmul : ∀ P : Finset (Set S), ∑ B ∈ P, ENNReal.ofReal ‖c • Φ B‖ =
      ENNReal.ofReal |c| * ∑ B ∈ P, ENNReal.ofReal ‖Φ B‖ := fun P ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg c)]
  refine le_antisymm (sSup_le ?_) (iSup₂_le ?_)
  · rintro r ⟨P, hP, hd, rfl⟩
    rw [hmul P]; exact le_iSup₂_of_le (∑ B ∈ P, ENNReal.ofReal ‖Φ B‖) ⟨P, hP, hd, rfl⟩ le_rfl
  · rintro r ⟨P, hP, hd, rfl⟩; rw [← hmul P]; exact le_sSup ⟨P, hP, hd, rfl⟩

end VariationSublinearity

/-! ### 3. Condition (E), Order Continuity, and the Li–Yasuda Egoroff Theorem -/

section ConditionEAndEgoroff

variable {S : Type*} [MeasurableSpace S]

/-- Under monotonicity on measurable sets and `μ ∅ = 0`, Li–Yasuda's condition (E) implies
order-continuity (`IsOrderContinuousENNReal μ`). -/
theorem HasConditionE.isOrderContinuousENNReal {μ : Set S → ℝ≥0∞}
    (hE : HasConditionE μ) (h0 : μ ∅ = 0)
    (hmono : ∀ ⦃A B : Set S⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → μ A ≤ μ B) :
    IsOrderContinuousENNReal μ := by
  intro A hA hanti hinter
  obtain ⟨n_seq, _, _, _, htend⟩ := hE (fun _ n ↦ A n) (fun _ ↦ ∅) (fun _ n ↦ hA n)
    (fun _ ↦ hanti) (fun _ ↦ hinter) (by simp [h0])
  have htail_meas : ∀ k, MeasurableSet {x : S | ∃ p, k ≤ p ∧ x ∈ A (n_seq p)} := fun k ↦ by
    rw [show {x : S | ∃ p, k ≤ p ∧ x ∈ A (n_seq p)} = ⋃ p, ⋃ (_ : k ≤ p), A (n_seq p) by
      ext x; simp]
    exact MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun _ ↦ hA (n_seq p)
  have hsubseq : Tendsto (fun k ↦ μ (A (n_seq k))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend (fun _ ↦ bot_le)
      fun k ↦ hmono (hA (n_seq k)) (htail_meas k) (fun _ hx ↦ ⟨k, le_rfl, hx⟩)
  have hanti_μ : Antitone (fun n ↦ μ (A n)) := fun i j hij ↦ hmono (hA j) (hA i) (hanti hij)
  rw [ENNReal.tendsto_atTop_zero] at hsubseq ⊢
  intro ε hε; obtain ⟨K, hK⟩ := hsubseq ε hε
  exact ⟨n_seq K, fun n hn_ge ↦ (hanti_μ hn_ge).trans (hK K le_rfl)⟩

/-- For a monotone nonnegative real-valued set function with `ν ∅ = 0`, `HasConditionEReal ν`
implies `IsOrderContinuousSetFun ν`. -/
theorem HasConditionEReal.isOrderContinuousSetFun {ν : Set S → ℝ}
    (hE : HasConditionEReal ν) (h0 : ν ∅ = 0)
    (hnonneg : ∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A) (hmono : IsMonotoneSetFun ν) :
    IsOrderContinuousSetFun ν := by
  have hoc := HasConditionE.isOrderContinuousENNReal hE (by simp [h0])
    (fun A B hA hB hAB ↦ ENNReal.ofReal_le_ofReal (hmono hA hB hAB))
  intro A hA hanti hinter; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := (ENNReal.tendsto_atTop_zero.mp (hoc A hA hanti hinter))
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  refine ⟨M, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg (hA n))]
  have hle : ν (A n) ≤ ε / 2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hM n hn)
  linarith

/-- Every order-continuous Drewnowski submeasure is σ-subadditive. -/
theorem IsSubmeasure.isSigmaSubadditiveReal_of_isOrderContinuous {ν : Set S → ℝ}
    (hsub : IsSubmeasure ν) (hoc : IsOrderContinuousSetFun ν) :
    IsSigmaSubadditiveReal ν := by
  rw [isSigmaSubadditiveReal_iff_real (fun _ hA ↦ hsub.nonneg hA)]
  intro A hA _ hsum
  let U := ⋃ n, A n
  have hUm : MeasurableSet U := MeasurableSet.iUnion hA
  let R : ℕ → Set S := fun N ↦ U \ ⋃ i ∈ Finset.range N, A i
  have hRm : ∀ N, MeasurableSet (R N) :=
    fun N ↦ hUm.diff ((Finset.range N).measurableSet_biUnion fun i _ ↦ hA i)
  have hR_anti : Antitone R := fun M N hMN ↦ sdiff_subset_sdiff_right fun x hx ↦ by
    rcases mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hMN), hxi⟩
  have hR_inter : (⋂ N, R N) = ∅ := by
    ext x; simp only [R, U, mem_iInter, Set.mem_sdiff, mem_iUnion, Finset.mem_range,
      mem_empty_iff_false, iff_false, not_forall, not_and, not_not]
    classical
    by_cases hx : ∃ i, x ∈ A i
    · rcases hx with ⟨n, hn⟩; exact ⟨n + 1, fun _ ↦ ⟨n, Nat.lt_succ_self n, hn⟩⟩
    · exact ⟨0, fun h ↦ False.elim (hx h)⟩
  have hbound : ∀ N, ν U ≤ (∑ i ∈ Finset.range N, ν (A i)) + ν (R N) := fun N ↦ by
    classical
    have hFm := (Finset.range N).measurableSet_biUnion fun i _ ↦ hA i
    have hcover : U ⊆ (⋃ i ∈ Finset.range N, A i) ∪ R N := fun x hx ↦
      if hm : x ∈ ⋃ i ∈ Finset.range N, A i then Or.inl hm else Or.inr ⟨hx, hm⟩
    calc ν U ≤ ν ((⋃ i ∈ Finset.range N, A i) ∪ R N) :=
          hsub.isMonotoneSetFun hUm (hFm.union (hRm N)) hcover
      _ ≤ ν (⋃ i ∈ Finset.range N, A i) + ν (R N) := hsub.union_le hFm (hRm N)
      _ ≤ (∑ i ∈ Finset.range N, ν (A i)) + ν (R N) :=
          add_le_add (hsub.biUnion_finset_le (Finset.range N) fun i _ ↦ hA i) le_rfl
  exact ge_of_tendsto
    (by simpa using (hsum.hasSum.tendsto_sum_nat).add (hoc R hRm hR_anti hR_inter))
    (Eventually.of_forall hbound)

/-- Every finite measure `μ : Measure S` satisfies Li–Yasuda's condition (E). -/
theorem Measure.hasConditionE (μ : Measure S) [IsFiniteMeasure μ] :
    HasConditionE (fun A ↦ μ A) := by
  intro B B_lim hB hanti hinter hnull
  have hlim_zero : ∀ m, μ (B_lim m) = 0 := fun m ↦
    le_antisymm ((measure_mono (subset_iUnion B_lim m)).trans_eq hnull) bot_le
  have hex : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, μ (B m n) ≤ (2⁻¹ : ℝ≥0∞) ^ m := fun m ↦ by
    have htend : Tendsto (fun n ↦ μ (B m n)) atTop (𝓝 0) := by
      rw [← hlim_zero m, ← hinter m]
      exact tendsto_measure_iInter_atTop (fun n ↦ (hB m n).nullMeasurableSet) (hanti m)
        ⟨0, measure_ne_top μ _⟩
    exact (ENNReal.tendsto_atTop_zero.mp htend) ((2⁻¹ : ℝ≥0∞) ^ m) (ENNReal.pow_pos (by simp) m)
  choose N_ witness_N using hex
  let n_seq : ℕ → ℕ := Nat.rec (N_ 0) fun p prev ↦ max (prev + 1) (N_ (p + 1))
  have hn_strict : StrictMono n_seq :=
    strictMono_nat_of_lt_succ fun p ↦ Nat.lt_of_succ_le (le_max_left _ _)
  have hn_ge : ∀ p, N_ p ≤ n_seq p := fun p ↦ by
    rcases p with _ | p; exacts [le_rfl, le_max_right _ _]
  refine ⟨n_seq, id, hn_strict, strictMono_id, ?_⟩
  have hle_tail : ∀ k, μ {x : S | ∃ p, k ≤ p ∧ x ∈ B p (n_seq p)} ≤
      ∑' j, μ (B (j + k) (n_seq (j + k))) := fun k ↦ by
    have heq : {x : S | ∃ p, k ≤ p ∧ x ∈ B p (n_seq p)} = ⋃ j, B (j + k) (n_seq (j + k)) := by
      ext x; simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨p, hp, hx⟩ ↦ ⟨p - k, by simpa [Nat.sub_add_cancel hp] using hx⟩,
        fun ⟨j, hx⟩ ↦ ⟨j + k, Nat.le_add_left k j, hx⟩⟩
    rw [heq]; exact measure_iUnion_le _
  have hsum_ne_top : (∑' p, μ (B p (n_seq p))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun p ↦ witness_N p (n_seq p) (hn_ge p))
    rw [ENNReal.tsum_geometric_two]; exact ENNReal.ofNat_ne_top
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_sum_nat_add (fun p ↦ μ (B p (n_seq p))) hsum_ne_top) (fun _ ↦ bot_le) hle_tail

/-- **Li–Yasuda Egoroff theorem**: if `μ : Set S → ℝ≥0∞` satisfies `μ ∅ = 0`, monotonicity on
arbitrary subsets, and `HasConditionE μ`, and a sequence of measurable real functions `f n`
converges `μ`-almost everywhere to a measurable `g`, then for every `ε > 0` there exists a
measurable set `F` with `μ F < ε` such that `f` converges uniformly to `g` on `Fᶜ`. -/
theorem tendstoUniformlyOn_of_hasConditionE {μ : Set S → ℝ≥0∞}
    (h0 : μ ∅ = 0) (hmono : ∀ ⦃A B : Set S⦄, A ⊆ B → μ A ≤ μ B) (hcondE : HasConditionE μ)
    {f : ℕ → S → ℝ} {g : S → ℝ} (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hae : AeENNReal μ (fun s ↦ Tendsto (fun n ↦ f n s) atTop (𝓝 (g s))))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ F : Set S, MeasurableSet F ∧ μ F < ε ∧ TendstoUniformlyOn f g atTop Fᶜ := by
  obtain ⟨E, hEm, hE0, hconv⟩ := hae
  let B : ℕ → ℕ → Set S := fun m n ↦
    E ∪ ⋃ (j : ℕ) (_ : n ≤ j), {s : S | (1 : ℝ) / (m + 1) ≤ |f j s - g s|}
  let B_lim : ℕ → Set S := fun m ↦ ⋂ n, B m n
  have hBm : ∀ m n, MeasurableSet (B m n) := fun m n ↦ hEm.union <|
    MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_le measurable_const (continuous_abs.measurable.comp ((hf j).sub hg))
  have hB_anti : ∀ m, Antitone (B m) := fun m n₁ n₂ hn ↦
    union_subset_union_right E (iUnion₂_mono' fun j hj ↦ ⟨j, hn.trans hj, Subset.rfl⟩)
  have hB_lim_sub : (⋃ m, B_lim m) ⊆ E := fun s hs ↦ by
    rw [mem_iUnion] at hs; rcases hs with ⟨m, hm⟩; by_contra hsE
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hconv s hsE) (1 / (m + 1)) (by positivity)
    rcases mem_iInter.mp hm N with hsE' | hex
    · exact hsE hsE'
    · rcases mem_iUnion₂.mp hex with ⟨j, hj, hge⟩
      have hge' : (1 : ℝ) / (m + 1) ≤ |f j s - g s| := hge
      exact not_lt_of_ge hge' (by simpa [Real.dist_eq] using hN j hj)
  have hnull : μ (⋃ m, B_lim m) = 0 := by
    by_cases hne : (⋃ m, B_lim m).Nonempty
    · exact le_antisymm ((hmono hB_lim_sub).trans_eq hE0) bot_le
    · rw [not_nonempty_iff_eq_empty.mp hne, h0]
  obtain ⟨n_seq, m_seq, _, hm_strict, htend_tail⟩ :=
    hcondE B B_lim hBm hB_anti (fun _ ↦ rfl) hnull
  obtain ⟨K, hK⟩ := (htend_tail.eventually (gt_mem_nhds hε)).exists
  let F : Set S := {s : S | ∃ p, K ≤ p ∧ s ∈ B (m_seq p) (n_seq p)}
  have hFm : MeasurableSet F := by
    rw [show F = ⋃ p, ⋃ (_ : K ≤ p), B (m_seq p) (n_seq p) by ext s; simp [F]]
    exact MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun _ ↦ hBm (m_seq p) (n_seq p)
  refine ⟨F, hFm, hK, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  let P := max K M
  have hinv_lt : (1 : ℝ) / (m_seq P + 1) < δ := by
    have hmpos : (0 : ℝ) < m_seq P + 1 := by positivity
    rw [div_lt_iff₀ hmpos]
    have hgt : 1 < δ * M := by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hM
    have hM_le : (M : ℝ) < m_seq P + 1 := by
      exact_mod_cast Nat.lt_succ_of_le ((le_max_right K M).trans (hm_strict.id_le P))
    nlinarith
  rw [eventually_atTop]; refine ⟨n_seq P, fun j hj s hsF ↦ ?_⟩
  have hsB : s ∉ B (m_seq P) (n_seq P) := fun hsB ↦ hsF ⟨P, le_max_left K M, hsB⟩
  have hlt : |f j s - g s| < 1 / (m_seq P + 1) := by
    by_contra hnot; exact hsB (Or.inr (mem_iUnion₂.mpr ⟨j, hj, not_lt.mp hnot⟩))
  rw [Real.dist_eq, abs_sub_comm]; exact hlt.trans hinv_lt

/-- Under `μ ∅ = 0`, subset monotonicity, and `HasConditionE μ`, `μ`-almost-everywhere pointwise
convergence of measurable real functions implies convergence in `μ`-measure:
`μ {s | δ ≤ |f n s - g s|} → 0` for every `δ > 0`. -/
theorem tendsto_measure_ge_of_hasConditionE {μ : Set S → ℝ≥0∞}
    (h0 : μ ∅ = 0) (hmono : ∀ ⦃A B : Set S⦄, A ⊆ B → μ A ≤ μ B) (hcondE : HasConditionE μ)
    {f : ℕ → S → ℝ} {g : S → ℝ} (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hae : AeENNReal μ (fun s ↦ Tendsto (fun n ↦ f n s) atTop (𝓝 (g s))))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ μ {s : S | δ ≤ |f n s - g s|}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]; intro ε hε
  obtain ⟨F, _, hFε, hunif⟩ := tendstoUniformlyOn_of_hasConditionE h0 hmono hcondE hf hg hae hε
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif δ hδ).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ (hmono fun s hs ↦ ?_).trans hFε.le⟩
  by_contra hsF
  exact not_lt_of_ge hs (by simpa [Real.dist_eq, abs_sub_comm] using hN n hn s hsF)

end ConditionEAndEgoroff

/-! ### 4. Variation-Setwise Convergence and Unique Atom Point Theorem -/

section SetwiseAndAtoms

/-- Setwise convergence in variation of `ν_seq` to `ν`:
`setVariation (fun B ↦ ν_seq n B - ν B) A → 0` for every measurable `A`. -/
def TendstoSetVariation {S : Type*} [MeasurableSpace S]
    (ν_seq : ℕ → Set S → ℝ) (ν : Set S → ℝ) : Prop :=
  ∀ ⦃A : Set S⦄, MeasurableSet A →
    Tendsto (fun n ↦ setVariation (fun B ↦ ν_seq n B - ν B) A) atTop (𝓝 0)

lemma tendstoSetVariation_def {S : Type*} [MeasurableSpace S]
    (ν_seq : ℕ → Set S → ℝ) (ν : Set S → ℝ) : TendstoSetVariation ν_seq ν =
    (∀ ⦃A : Set S⦄, MeasurableSet A →
      Tendsto (fun n ↦ setVariation (fun B ↦ ν_seq n B - ν B) A) atTop (𝓝 0)) := rfl

@[simp, grind =] lemma tendstoSetVariation_iff {S : Type*} [MeasurableSpace S]
    {ν_seq : ℕ → Set S → ℝ} {ν : Set S → ℝ} : TendstoSetVariation ν_seq ν ↔
    ∀ ⦃A : Set S⦄, MeasurableSet A →
      Tendsto (fun n ↦ setVariation (fun B ↦ ν_seq n B - ν B) A) atTop (𝓝 0) := Iff.rfl

/-- Variation-setwise convergence `TendstoSetVariation ν_seq ν` implies pointwise convergence
`ν_seq n A → ν A` on every measurable set `A`. -/
theorem TendstoSetVariation.tendsto_apply {S : Type*} [MeasurableSpace S]
    {ν_seq : ℕ → Set S → ℝ} {ν : Set S → ℝ} (h : TendstoSetVariation ν_seq ν)
    {A : Set S} (hA : MeasurableSet A) : Tendsto (fun n ↦ ν_seq n A) atTop (𝓝 (ν A)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have htend_enn : Tendsto (fun n ↦ ENNReal.ofReal ‖ν_seq n A - ν A‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h hA) (fun _ ↦ bot_le)
      (fun n ↦ ofReal_norm_le_setVariation (Φ := fun B ↦ ν_seq n B - ν B) hA)
  have htend_nn : Tendsto (fun n ↦ (‖ν_seq n A - ν A‖₊ : ℝ≥0∞)) atTop
      (𝓝 ((0 : ℝ≥0) : ℝ≥0∞)) :=
    htend_enn.congr fun n ↦ by rw [ofReal_norm, eNorm_eq_nnNorm]
  exact NNReal.tendsto_coe.mpr (ENNReal.tendsto_coe.mp htend_nn)

/-- When `ν_seq n` and `ν` are finitely additive and `ν_seq n B ≤ ν B` on all measurable sets `B`,
`TendstoSetVariation ν_seq ν` is equivalent to setwise convergence `ν_seq n A → ν A`. -/
theorem tendstoSetVariation_iff_tendsto_apply_of_le {S : Type*} [MeasurableSpace S]
    {ν_seq : ℕ → Set S → ℝ} {ν : Set S → ℝ}
    (hadd_seq : ∀ n, IsFinitelyAdditiveSetFun (ν_seq n)) (hadd : IsFinitelyAdditiveSetFun ν)
    (hle : ∀ n ⦃B : Set S⦄, MeasurableSet B → ν_seq n B ≤ ν B) :
    TendstoSetVariation ν_seq ν ↔
      ∀ ⦃A : Set S⦄, MeasurableSet A → Tendsto (fun n ↦ ν_seq n A) atTop (𝓝 (ν A)) := by
  refine ⟨fun h _ hA ↦ h.tendsto_apply hA, fun h A hA ↦ ?_⟩
  have hvar_eq : ∀ n, setVariation (fun B ↦ ν_seq n B - ν B) A =
      ENNReal.ofReal (ν A - ν_seq n A) := fun n ↦ by
    have hdiff_add : IsFinitelyAdditiveSetFun (fun B ↦ ν B - ν_seq n B) := by
      refine ⟨by simp [hadd.1, (hadd_seq n).1], fun B₁ B₂ hB₁ hB₂ hd ↦ ?_⟩
      dsimp only; rw [hadd.2 hB₁ hB₂ hd, (hadd_seq n).2 hB₁ hB₂ hd]; ring
    calc setVariation (fun B ↦ ν_seq n B - ν B) A
        = setVariation (fun B ↦ -(ν B - ν_seq n B)) A := by congr 1; ext B; ring
      _ = setVariation (fun B ↦ ν B - ν_seq n B) A := setVariation_neg_fun _ A
      _ = ENNReal.ofReal (ν A - ν_seq n A) :=
          hdiff_add.setVariation_eq_ofReal (fun _ hB ↦ sub_nonneg.mpr (hle n hB)) hA
  simp_rw [hvar_eq]
  have htend_sub : Tendsto (fun n ↦ ν A - ν_seq n A) atTop (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := ν A)).sub (h hA)
  exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_sub).trans (by simp)

/-- Concrete submeasure on `ℕ` (with discrete measurable space `⊤`): `1` on nonempty sets, `0` on
`∅`. Used with `natCutoffSubmeasureSeq` to separate pointwise setwise convergence from
`TendstoSetVariation`. -/
noncomputable def natIndicatorSubmeasure : Set ℕ → ℝ :=
  by classical exact fun A ↦ if A.Nonempty then 1 else 0

lemma natIndicatorSubmeasure_def :
    natIndicatorSubmeasure = by classical exact fun A ↦ if A.Nonempty then 1 else 0 := rfl

/-- Cutoff submeasure sequence on `ℕ`: `1` if `A ∩ {k | k ≤ n}` is nonempty, else `0`. -/
noncomputable def natCutoffSubmeasureSeq (n : ℕ) : Set ℕ → ℝ :=
  by classical exact fun A ↦ if (A ∩ {k : ℕ | k ≤ n}).Nonempty then 1 else 0

lemma natCutoffSubmeasureSeq_def (n : ℕ) : natCutoffSubmeasureSeq n =
    by classical exact fun A ↦ if (A ∩ {k : ℕ | k ≤ n}).Nonempty then 1 else 0 := rfl

/-- Separating witness on `(ℕ, ⊤)`: `natCutoffSubmeasureSeq n` and `natIndicatorSubmeasure` are
Drewnowski submeasures with `natCutoffSubmeasureSeq n ≤ natIndicatorSubmeasure` and
`natCutoffSubmeasureSeq n A → natIndicatorSubmeasure A` for every `A ⊆ ℕ`, yet
`¬ TendstoSetVariation natCutoffSubmeasureSeq natIndicatorSubmeasure`. -/
theorem exists_submeasure_tendsto_apply_not_tendstoSetVariation :
    let mN : MeasurableSpace ℕ := ⊤
    (∀ n, IsSubmeasure (natCutoffSubmeasureSeq n)) ∧ IsSubmeasure natIndicatorSubmeasure ∧
      (∀ n A, natCutoffSubmeasureSeq n A ≤ natIndicatorSubmeasure A) ∧ (∀ A : Set ℕ,
        Tendsto (fun n ↦ natCutoffSubmeasureSeq n A) atTop (𝓝 (natIndicatorSubmeasure A))) ∧
      ¬ @TendstoSetVariation ℕ mN natCutoffSubmeasureSeq natIndicatorSubmeasure := by
  classical
  let mN : MeasurableSpace ℕ := ⊤
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨by simp [natCutoffSubmeasureSeq_def],
      fun A _ ↦ by simp only [natCutoffSubmeasureSeq_def]; split_ifs <;> norm_num,
      fun A B _ _ hAB ↦ ?_, fun A B _ _ _ ↦ ?_⟩
    · simp only [natCutoffSubmeasureSeq_def]; split_ifs with h₁ h₂
      · exact le_rfl
      · exact False.elim (h₂ (h₁.mono (inter_subset_inter_left _ hAB)))
      · norm_num
      · exact le_rfl
    · simp only [natCutoffSubmeasureSeq_def]
      by_cases hA₁ : (A ∩ {k : ℕ | k ≤ n}).Nonempty <;>
        by_cases hB₁ : (B ∩ {k : ℕ | k ≤ n}).Nonempty <;>
        by_cases hU : ((A ∪ B) ∩ {k : ℕ | k ≤ n}).Nonempty <;>
        simp only [hA₁, hB₁, hU, ↓reduceIte] <;> try linarith
      rcases hU with ⟨x, hxAB | hxAB, hxn⟩
      · exact False.elim (hA₁ ⟨x, hxAB, hxn⟩)
      · exact False.elim (hB₁ ⟨x, hxAB, hxn⟩)
  · refine ⟨by simp [natIndicatorSubmeasure_def],
      fun A _ ↦ by simp only [natIndicatorSubmeasure_def]; split_ifs <;> norm_num,
      fun A B _ _ hAB ↦ ?_, fun A B _ _ _ ↦ ?_⟩
    · simp only [natIndicatorSubmeasure_def]; split_ifs with h₁ h₂
      · exact le_rfl
      · exact False.elim (h₂ (h₁.mono hAB))
      · norm_num
      · exact le_rfl
    · simp only [natIndicatorSubmeasure_def]
      by_cases hA₁ : A.Nonempty <;> by_cases hB₁ : B.Nonempty <;>
        by_cases hU : (A ∪ B).Nonempty <;> simp only [hA₁, hB₁, hU, ↓reduceIte] <;> try linarith
      rcases hU with ⟨x, hxA | hxB⟩
      · exact False.elim (hA₁ ⟨x, hxA⟩)
      · exact False.elim (hB₁ ⟨x, hxB⟩)
  · intro n A; simp only [natCutoffSubmeasureSeq_def, natIndicatorSubmeasure_def]
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact False.elim (h₂ (h₁.mono inter_subset_left))
    · norm_num
    · exact le_rfl
  · intro A
    by_cases hA : A.Nonempty
    · rcases hA with ⟨k, hk⟩
      have hev : ∀ᶠ n in atTop, natCutoffSubmeasureSeq n A = 1 :=
        eventually_atTop.mpr ⟨k, fun n hn ↦ by
          simp [natCutoffSubmeasureSeq_def, show (A ∩ {m : ℕ | m ≤ n}).Nonempty from ⟨k, hk, hn⟩]⟩
      rw [show natIndicatorSubmeasure A = 1 by
        simp [natIndicatorSubmeasure_def, show A.Nonempty from ⟨k, hk⟩]]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · simp [not_nonempty_iff_eq_empty.mp hA, natCutoffSubmeasureSeq_def, natIndicatorSubmeasure_def]
  · intro hvar
    have htend := @hvar Set.univ trivial
    have hge_one : ∀ n, (1 : ℝ≥0∞) ≤ @setVariation ℕ mN ℝ _
        (fun B ↦ natCutoffSubmeasureSeq n B - natIndicatorSubmeasure B) Set.univ := fun n ↦ by
      have hnot : ¬ ({n + 1} ∩ {k : ℕ | k ≤ n}).Nonempty := by
        rintro ⟨x, hx₁, hx₂⟩
        have hx : x = n + 1 := mem_singleton_iff.mp hx₁
        have hle : x ≤ n := hx₂
        omega
      have hval : ‖natCutoffSubmeasureSeq n {n + 1} - natIndicatorSubmeasure {n + 1}‖ = 1 := by
        simp only [natCutoffSubmeasureSeq_def, natIndicatorSubmeasure_def, hnot, ↓reduceIte,
          singleton_nonempty]
        norm_num
      have hle_sing : ENNReal.ofReal ‖natCutoffSubmeasureSeq n {n + 1} -
            natIndicatorSubmeasure {n + 1}‖ ≤
          @setVariation ℕ mN ℝ _
            (fun B ↦ natCutoffSubmeasureSeq n B - natIndicatorSubmeasure B) {n + 1} :=
        @ofReal_norm_le_setVariation ℕ ℝ mN _
          (fun B ↦ natCutoffSubmeasureSeq n B - natIndicatorSubmeasure B) {n + 1} trivial
      calc (1 : ℝ≥0∞) = ENNReal.ofReal ‖natCutoffSubmeasureSeq n {n + 1} -
              natIndicatorSubmeasure {n + 1}‖ := by simp [hval]
        _ ≤ _ := hle_sing.trans (@setVariation_mono ℕ ℝ mN _ _ {n + 1} Set.univ (subset_univ _))
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds one_pos)).exists
    exact not_lt_of_ge (hge_one N) hN

private lemma exists_isCompact_pos_of_pos {S : Type*} [TopologicalSpace S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] {ν : Set S → ℝ}
    (hnonneg : ∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A)
    (hmono : IsMonotoneSetFun ν) (hnull : IsNullAdditiveSetFun ν)
    (hreg : IsRegularBorelSetFun ν) {C : Set S} (hCm : MeasurableSet C) (hCpos : 0 < ν C) :
    ∃ K : Set S, IsCompact K ∧ K ⊆ C ∧ 0 < ν K := by
  obtain ⟨K, D, hKc, hDo, hKC, hCD, hDK⟩ := hreg hCm (ν C) hCpos
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  refine ⟨K, hKc, hKC, ?_⟩
  by_contra hle
  have hK0 : ν K = 0 := le_antisymm (not_lt.mp hle) (hnonneg hKm)
  have hlt : ν (C \ K) < ν C :=
    (hmono (hCm.diff hKm) (hDo.measurableSet.diff hKm) (sdiff_le_sdiff_right hCD)).trans_lt hDK
  have heq : ν C = ν (C \ K) := by
    calc ν C = ν ((C \ K) ∪ K) := congrArg ν (sdiff_union_of_subset hKC).symm
      _ = ν (C \ K) := hnull (hCm.diff hKm) hKm hK0
  linarith

/-- **Li–Mesiar–Pap unique atom point theorem**: on a Hausdorff Borel space `S`, if a real-valued
set function `ν` satisfies `ν ∅ = 0`, nonnegativity on measurable sets, `IsMonotoneSetFun ν`,
`IsNullAdditiveSetFun ν`, and `IsRegularBorelSetFun ν`, then every atom `B` of `ν` contains a
unique point `b ∈ B` such that `ν {b} = ν B` and `ν (B \ {b}) = 0`. -/
theorem existsUnique_mem_atom_of_isRegularBorelSetFun {S : Type*}
    [TopologicalSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    {ν : Set S → ℝ} (h0 : ν ∅ = 0) (hnonneg : ∀ ⦃A : Set S⦄, MeasurableSet A → 0 ≤ ν A)
    (hmono : IsMonotoneSetFun ν) (hnull : IsNullAdditiveSetFun ν)
    (hreg : IsRegularBorelSetFun ν) {B : Set S} (hB : IsSetFunAtom ν B) :
    ∃! b : S, b ∈ B ∧ ν {b} = ν B ∧ ν (B \ {b}) = 0 := by
  rcases hB with ⟨hBm, hBpos, hatom⟩
  have hfull_of_pos : ∀ {C : Set S}, MeasurableSet C → C ⊆ B → 0 < ν C →
      ν C = ν B ∧ ν (B \ C) = 0 := fun {C} hCm hCB hCpos ↦ by
    rcases hatom hCm hCB with hC0 | hdiff0
    · linarith
    · refine ⟨?_, hdiff0⟩
      calc ν C = ν (C ∪ (B \ C)) := (hnull hCm (hBm.diff hCm) hdiff0).symm
        _ = ν B := congrArg ν (union_sdiff_cancel hCB)
  obtain ⟨K₀, hK₀c, hK₀B, hK₀pos⟩ := exists_isCompact_pos_of_pos hnonneg hmono hnull hreg hBm hBpos
  let ℱ : Set (Set S) := {K : Set S | IsCompact K ∧ K ⊆ B ∧ 0 < ν K}
  have hK₀_mem : K₀ ∈ ℱ := ⟨hK₀c, hK₀B, hK₀pos⟩
  have hℱ_inter : ∀ {K₁ K₂ : Set S}, K₁ ∈ ℱ → K₂ ∈ ℱ → K₁ ∩ K₂ ∈ ℱ := by
    intro K₁ K₂ ⟨hK₁c, hK₁B, hK₁pos⟩ ⟨hK₂c, hK₂B, hK₂pos⟩
    have hK₁m := hK₁c.isClosed.measurableSet; have hK₂m := hK₂c.isClosed.measurableSet
    have hdiff₁ := (hfull_of_pos hK₁m hK₁B hK₁pos).2
    have hdiff₂ := (hfull_of_pos hK₂m hK₂B hK₂pos).2
    have hdiff_inter_null : ν (B \ (K₁ ∩ K₂)) = 0 := by
      rw [sdiff_inf, hnull (hBm.diff hK₁m) (hBm.diff hK₂m) hdiff₂, hdiff₁]
    have hinter_m := hK₁m.inter hK₂m
    have hinter_sub : K₁ ∩ K₂ ⊆ B := inter_subset_left.trans hK₁B
    have hinter_pos : 0 < ν (K₁ ∩ K₂) := by
      have heq : ν (K₁ ∩ K₂) = ν B := by
        calc ν (K₁ ∩ K₂) = ν ((K₁ ∩ K₂) ∪ (B \ (K₁ ∩ K₂))) :=
              (hnull hinter_m (hBm.diff hinter_m) hdiff_inter_null).symm
          _ = ν B := congrArg ν (union_sdiff_cancel hinter_sub)
      linarith
    exact ⟨hK₁c.inter hK₂c, hinter_sub, hinter_pos⟩
  have hℱ_fin_nonempty : ∀ a ⊆ ℱ, a.Finite → (K₀ ∩ ⋂₀ a).Nonempty := fun a ha_sub ha_fin ↦ by
    classical
    lift a to Finset (Set S) using ha_fin
    have hmem_ℱ : (K₀ ∩ ⋂₀ (a : Set (Set S))) ∈ ℱ := by
      induction a using Finset.induction_on with
      | empty => simpa using hK₀_mem
      | @insert K₁ s _ ih =>
        have hK₁_ℱ : K₁ ∈ ℱ := ha_sub (by simp)
        have hs_sub : (↑s : Set (Set S)) ⊆ ℱ := fun K hK ↦ ha_sub (by simp [hK])
        rw [show K₀ ∩ ⋂₀ ((insert K₁ s : Finset (Set S)) : Set (Set S)) =
            K₁ ∩ (K₀ ∩ ⋂₀ (s : Set (Set S))) by ext x; simp [and_left_comm]]
        exact hℱ_inter hK₁_ℱ (ih hs_sub)
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hpos := hmem_ℱ.2.2; rw [hemp, h0] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨b, hbK₀, hbℱ⟩ :=
    hK₀c.nonempty_inter_sInter (fun K (hK : K ∈ ℱ) ↦ hK.1.isClosed) hℱ_fin_nonempty
  have hbB : b ∈ B := hK₀B hbK₀
  have hb_meas : MeasurableSet ({b} : Set S) := isClosed_singleton.measurableSet
  have hb_pos : 0 < ν {b} := by
    by_contra hle
    have hb0 : ν {b} = 0 := le_antisymm (not_lt.mp hle) (hnonneg hb_meas)
    have hBb_m : MeasurableSet (B \ {b}) := hBm.diff hb_meas
    have hBb_eq : ν (B \ {b}) = ν B := by
      calc ν (B \ {b}) = ν ((B \ {b}) ∪ {b}) := (hnull hBb_m hb_meas hb0).symm
        _ = ν B := congrArg ν (sdiff_union_of_subset (singleton_subset_iff.mpr hbB))
    obtain ⟨K, hKc, hKBb, hKpos⟩ :=
      exists_isCompact_pos_of_pos hnonneg hmono hnull hreg hBb_m (by linarith)
    have hbK : b ∈ K := mem_sInter.mp hbℱ K ⟨hKc, hKBb.trans sdiff_subset, hKpos⟩
    exact (hKBb hbK).2 rfl
  have hb_full := hfull_of_pos hb_meas (singleton_subset_iff.mpr hbB) hb_pos
  refine ⟨b, ⟨hbB, hb_full.1, hb_full.2⟩, ?_⟩
  rintro b' ⟨hb'B, hb'eq, -⟩; by_contra hne
  have hb'_le : ν {b'} ≤ ν (B \ {b}) :=
    hmono isClosed_singleton.measurableSet (hBm.diff hb_meas) (singleton_subset_iff.mpr ⟨hb'B, hne⟩)
  linarith [hb_full.2, hb'eq, hBpos]

end SetwiseAndAtoms

end MeasureTheory
