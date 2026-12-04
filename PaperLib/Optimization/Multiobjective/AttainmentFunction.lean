/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Multiobjective.HypervolumeIndicator

/-!
# Empirical Attainment Functions and Single-Objective Best-So-Far Trajectories

This module develops order-theoretic attainment predicates, first-order and second-order empirical
attainment functions (EAFs) over arbitrary preorders, Pareto-minimal archive invariance,
dominated-region bridges on `ι → ℝ`, and single-objective best-so-far trajectory graphs on `ℝ × ℝ`
in `namespace PaperLib.Optimization.Multiobjective`. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

* `PaperLib.Optimization.Multiobjective.Attains`: order-theoretic attainment `∃ s ∈ S, s ≤ y`
  over an arbitrary preorder `[Preorder α]`.
* `PaperLib.Optimization.Multiobjective.empiricalAttainment`: first-order empirical attainment
  function giving the fraction of runs in a finite index type `κ` attaining a target `y`.
* `PaperLib.Optimization.Multiobjective.secondOrderAttainment`: second-order empirical attainment
  function measuring the fraction of runs jointly attaining targets `y₁` and `y₂`.
* `PaperLib.Optimization.Multiobjective.bestSoFar`: running minimum objective value over the
  first `t` evaluations (`1 ≤ t`) of a 0-indexed sequence `v : ℕ → ℝ` (`0` at `t = 0`).
* `PaperLib.Optimization.Multiobjective.trajectoryGraph`: two-dimensional runtime-quality trace
  `{(t, bestSoFar v t) | 1 ≤ t ≤ tMax}` in `ℝ × ℝ`.

## Main results

* `PaperLib.Optimization.Multiobjective.Attains.mono`,
  `PaperLib.Optimization.Multiobjective.Attains.of_subset`,
  `PaperLib.Optimization.Multiobjective.attains_paretoMinimalFinset_iff`,
  `PaperLib.Optimization.Multiobjective.attains_image_orderEmbedding_iff`,
  `PaperLib.Optimization.Multiobjective.mem_dominatedRegion_iff_attains`: monotonicity,
  Pareto-minimal archive invariance, order-embedding invariance, and bridge to
  `PaperLib.Optimization.Multiobjective.dominatedRegion` on `ι → ℝ`.
* `PaperLib.Optimization.Multiobjective.empiricalAttainment_nonneg`,
  `PaperLib.Optimization.Multiobjective.empiricalAttainment_le_one`,
  `PaperLib.Optimization.Multiobjective.empiricalAttainment_mono`,
  `PaperLib.Optimization.Multiobjective.empiricalAttainment_mono_subset`,
  `PaperLib.Optimization.Multiobjective.empiricalAttainment_paretoMinimalFinset`,
  `PaperLib.Optimization.Multiobjective.empiricalAttainment_comp_equiv`,
  `PaperLib.Optimization.Multiobjective.empiricalAttainment_eq_zero_iff`,
  `PaperLib.Optimization.Multiobjective.empiricalAttainment_pos_iff`,
  `PaperLib.Optimization.Multiobjective.empiricalAttainment_eq_one_iff`: `[0, 1]` bounds,
  target and subset monotonicity, Pareto-minimal invariance, re-indexing invariance, and boundary
  characterizations of the first-order EAF.
* `PaperLib.Optimization.Multiobjective.secondOrderAttainment_nonneg`,
  `PaperLib.Optimization.Multiobjective.secondOrderAttainment_le_min`,
  `PaperLib.Optimization.Multiobjective.secondOrderAttainment_mono`,
  `PaperLib.Optimization.Multiobjective.secondOrderAttainment_comm`,
  `PaperLib.Optimization.Multiobjective.secondOrderAttainment_paretoMinimalFinset`: nonnegativity,
  marginal minimum upper bound, symmetry, monotonicity, and archive invariance of the second-order
  EAF.
* `PaperLib.Optimization.Multiobjective.bestSoFar_succ`,
  `PaperLib.Optimization.Multiobjective.le_bestSoFar_iff`,
  `PaperLib.Optimization.Multiobjective.bestSoFar_antitone`,
  `PaperLib.Optimization.Multiobjective.attains_trajectoryGraph_iff`,
  `PaperLib.Optimization.Multiobjective.empiricalAttainment_trajectoryGraph`: running-minimum
  recurrence, antitonicity, and exact reduction of single-objective best-so-far curves to
  two-dimensional empirical attainment.

## References

* V. Grunert da Fonseca, C. M. Fonseca, and A. O. Hall, *Inferential performance assessment of
  stochastic optimisers and the attainment function*, in *Evolutionary Multi-Criterion
  Optimization* (EMO 2001), Lecture Notes in Comput. Sci. **1993**, Springer, Berlin, 2001,
  213–225.
* C. M. Fonseca, A. P. Guerreiro, M. López-Ibáñez, and L. Paquete, *On the computation of the
  empirical attainment function*, in *Evolutionary Multi-Criterion Optimization* (EMO 2011),
  Lecture Notes in Comput. Sci. **6576**, Springer, Berlin, 2011, 106–120.
* M. Ehrgott, *Multicriteria Optimization*, 2nd ed., Springer, Berlin, 2005, Ch. 2.
* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  2nd ed., Cambridge University Press, New York, Ch. 1–2, doi:10.1017/CBO9780511809088,
  ISBN 0-521-78451-4, MR1902334.
* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004),
  Cambridge University Press, Ch. 4 (Section 4.7), ISBN 978-0-521-83378-3.

## Tags

multiobjective optimization, empirical attainment function, Pareto dominance, best-so-far
trajectory, performance assessment
-/

public section

namespace PaperLib.Optimization.Multiobjective

/-! ### Order-theoretic attainment -/

section Attains

variable {α : Type*} [Preorder α]

/-- An approximation set `S : Set α` attains a target vector `y : α` if some point `s ∈ S`
satisfies `s ≤ y`. -/
def Attains (S : Set α) (y : α) : Prop :=
  ∃ s ∈ S, s ≤ y

/-- Characterization of `PaperLib.Optimization.Multiobjective.Attains`. -/
theorem attains_iff {S : Set α} {y : α} : Attains S y ↔ ∃ s ∈ S, s ≤ y :=
  Iff.rfl

/-- An element `s ∈ S` with `s ≤ y` witnesses `Attains S y`. -/
theorem attains_of_mem {S : Set α} {s y : α} (hs : s ∈ S) (hsy : s ≤ y) : Attains S y :=
  ⟨s, hs, hsy⟩

/-- Every element `s ∈ S` attains itself. -/
theorem Attains.self {S : Set α} {s : α} (hs : s ∈ S) : Attains S s :=
  ⟨s, hs, le_rfl⟩

/-- Attainment is upward-closed in the target vector `y`. -/
theorem Attains.mono {S : Set α} {y₁ y₂ : α} (h : Attains S y₁) (hy : y₁ ≤ y₂) :
    Attains S y₂ := by
  rcases h with ⟨s, hs, hsy⟩
  exact ⟨s, hs, hsy.trans hy⟩

/-- Attainment is monotone with respect to inclusion of approximation sets. -/
theorem Attains.of_subset {S T : Set α} {y : α} (h : Attains S y) (hST : S ⊆ T) :
    Attains T y := by
  rcases h with ⟨s, hs, hsy⟩
  exact ⟨s, hST hs, hsy⟩

/-- The empty approximation set attains no target. -/
@[simp]
theorem attains_empty (y : α) : ¬ Attains (∅ : Set α) y := by
  rintro ⟨_, hs, _⟩
  exact hs

/-- The universal approximation set attains every target. -/
@[simp]
theorem attains_univ (y : α) : Attains (Set.univ : Set α) y :=
  ⟨y, Set.mem_univ y, le_rfl⟩

/-- A singleton `{s}` attains `y` if and only if `s ≤ y`. -/
@[simp]
theorem attains_singleton_iff (s y : α) : Attains ({s} : Set α) y ↔ s ≤ y := by
  simp only [attains_iff, Set.mem_singleton_iff, exists_eq_left]

/-- An inserted set `insert s S` attains `y` iff `s ≤ y` or `S` attains `y`. -/
theorem attains_insert_iff (s y : α) (S : Set α) :
    Attains (insert s S) y ↔ s ≤ y ∨ Attains S y := by
  simp only [attains_iff, Set.mem_insert_iff, exists_eq_or_imp]

/-- A union `S ∪ T` attains `y` iff `S` attains `y` or `T` attains `y`. -/
theorem attains_union_iff (S T : Set α) (y : α) :
    Attains (S ∪ T) y ↔ Attains S y ∨ Attains T y := by
  simp only [attains_iff, Set.mem_union, or_and_right, exists_or]

/-- Filtering a finite archive `A` to its Pareto minimal elements `paretoMinimalFinset A`
preserves the set of attained targets. -/
@[simp]
theorem attains_paretoMinimalFinset_iff (A : Finset α) (y : α) :
    Attains (paretoMinimalFinset A : Set α) y ↔ Attains (A : Set α) y := by
  constructor
  · rintro ⟨s, hs, hsy⟩
    have hmem : s ∈ A := paretoMinimalFinset_subset (A := A) (Finset.mem_coe.mp hs)
    exact ⟨s, Finset.mem_coe.mpr hmem, hsy⟩
  · rintro ⟨s, hs, hsy⟩
    obtain ⟨m, hm, hms⟩ := exists_mem_paretoMinimalFinset_le (Finset.mem_coe.mp hs)
    exact ⟨m, Finset.mem_coe.mpr hm, hms.trans hsy⟩

/-- An order embedding `e : α ↪o β` preserves and reflects attainment on images. -/
theorem attains_image_orderEmbedding_iff {β : Type*} [Preorder β] (e : α ↪o β)
    (S : Set α) (y : α) :
    Attains (e '' S) (e y) ↔ Attains S y := by
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hsy⟩
    exact ⟨s, hs, e.le_iff_le.mp hsy⟩
  · rintro ⟨s, hs, hsy⟩
    exact ⟨e s, ⟨s, hs, rfl⟩, e.le_iff_le.mpr hsy⟩

end Attains

section DominatedRegionBridge

variable {ι : Type*}

/-- On `ι → ℝ`, a point `z` lies in the reference-bounded dominated region `dominatedRegion A r`
if and only if `A` attains `z` and `z ≤ r`. -/
theorem mem_dominatedRegion_iff_attains (A : Finset (ι → ℝ)) (r z : ι → ℝ) :
    z ∈ dominatedRegion A r ↔ Attains (A : Set (ι → ℝ)) z ∧ z ≤ r := by
  rw [mem_dominatedRegion_iff, attains_iff]
  constructor
  · rintro ⟨y, hy, hyz, hzr⟩
    exact ⟨⟨y, Finset.mem_coe.mpr hy, hyz⟩, hzr⟩
  · rintro ⟨⟨y, hy, hyz⟩, hzr⟩
    exact ⟨y, Finset.mem_coe.mp hy, hyz, hzr⟩

/-- Set-level characterization of `dominatedRegion A r` in terms of `Attains`. -/
theorem dominatedRegion_eq_setOf_attains (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    dominatedRegion A r = {z | Attains (A : Set (ι → ℝ)) z ∧ z ≤ r} := by
  ext z
  exact mem_dominatedRegion_iff_attains A r z

end DominatedRegionBridge

/-! ### Empirical attainment functions -/

section EmpiricalAttainment

section IndicatorAvg

variable {κ : Type*} [Fintype κ]

private noncomputable def avgIndicator (p : κ → Prop) : ℝ :=
  ((Fintype.card κ : ℝ)⁻¹) * ∑ i : κ, Set.indicator {i | p i} (1 : κ → ℝ) i

private lemma avgIndicator_of_isEmpty [IsEmpty κ] (p : κ → Prop) : avgIndicator p = 0 := by
  simp [avgIndicator]

private lemma avgIndicator_nonneg (p : κ → Prop) : 0 ≤ avgIndicator p := by
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) i

private lemma avgIndicator_le_one (p : κ → Prop) : avgIndicator p ≤ 1 := by
  unfold avgIndicator
  by_cases hκ : Fintype.card κ = 0
  · simp [hκ]
  · have hpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hκ)
    have hsum : (∑ i : κ, Set.indicator {i | p i} (1 : κ → ℝ) i) ≤ Fintype.card κ := by
      calc
        (∑ i : κ, Set.indicator {i | p i} (1 : κ → ℝ) i)
            ≤ ∑ _i : κ, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              by_cases hi : p i
              · simp only [Set.indicator_of_mem (s := {i | p i}) hi, Pi.one_apply, le_rfl]
              · simp only [Set.indicator_of_notMem (s := {i | p i}) hi, zero_le_one]
        _ = Fintype.card κ := by simp
    rw [inv_mul_le_iff₀ hpos]
    simpa using hsum

private lemma avgIndicator_mono {p q : κ → Prop} (hpq : ∀ i, p i → q i) :
    avgIndicator p ≤ avgIndicator q := by
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : p i
  · simp only [Set.indicator_of_mem (s := {i | p i}) hi,
      Set.indicator_of_mem (s := {i | q i}) (hpq i hi), Pi.one_apply, le_rfl]
  · simp only [Set.indicator_of_notMem (s := {i | p i}) hi]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) i

private lemma avgIndicator_congr {p q : κ → Prop} (hpq : ∀ i, p i ↔ q i) :
    avgIndicator p = avgIndicator q :=
  le_antisymm (avgIndicator_mono fun i hi ↦ (hpq i).mp hi)
    (avgIndicator_mono fun i hi ↦ (hpq i).mpr hi)

private lemma avgIndicator_comp_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ)
    (p : κ → Prop) : avgIndicator (p ∘ e) = avgIndicator p := by
  simp only [avgIndicator, Function.comp_apply, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

private lemma avgIndicator_eq_zero_iff (p : κ → Prop) :
    avgIndicator p = 0 ↔ ∀ i, ¬ p i := by
  constructor
  · intro h i hi
    have hcard : Fintype.card κ ≠ 0 := (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
    have hpos : (0 : ℝ) < (Fintype.card κ : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard))
    have hsum_zero : (∑ j : κ, Set.indicator {j | p j} (1 : κ → ℝ) j) = 0 := by
      unfold avgIndicator at h
      exact (mul_eq_zero.mp h).resolve_left hpos.ne'
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) j).mp hsum_zero i (Finset.mem_univ i)
    simp only [Set.indicator_of_mem (s := {j | p j}) hi] at hterm
    exact one_ne_zero hterm
  · intro h
    have hsum : (∑ i : κ, Set.indicator {i | p i} (1 : κ → ℝ) i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦
        Set.indicator_of_notMem (s := {i | p i}) (h i) _
    simp [avgIndicator, hsum]

private lemma avgIndicator_pos_iff (p : κ → Prop) :
    0 < avgIndicator p ↔ ∃ i, p i := by
  rw [lt_iff_le_and_ne, and_iff_right (avgIndicator_nonneg p), ne_comm,
    ne_eq, avgIndicator_eq_zero_iff]
  push Not
  rfl

private lemma avgIndicator_eq_one_iff [Nonempty κ] (p : κ → Prop) :
    avgIndicator p = 1 ↔ ∀ i, p i := by
  have hpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro h i
    unfold avgIndicator at h
    rw [inv_mul_eq_iff_eq_mul₀ hpos.ne', mul_one] at h
    have hle : ∀ j ∈ (Finset.univ : Finset κ),
        Set.indicator {j | p j} (1 : κ → ℝ) j ≤ (1 : ℝ) := fun j _ ↦ by
      by_cases hj : p j
      · simp only [Set.indicator_of_mem (s := {j | p j}) hj, Pi.one_apply, le_rfl]
      · simp only [Set.indicator_of_notMem (s := {j | p j}) hj, zero_le_one]
    have hsum_eq : (∑ j : κ, Set.indicator {j | p j} (1 : κ → ℝ) j) = ∑ _j : κ, (1 : ℝ) := by
      simpa using h
    have hterm : Set.indicator {j | p j} (1 : κ → ℝ) i = 1 :=
      (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq i (Finset.mem_univ i)
    by_contra hnot
    simp only [Set.indicator_of_notMem (s := {j | p j}) hnot] at hterm
    exact zero_ne_one hterm
  · intro h
    have hsum : (∑ i : κ, Set.indicator {i | p i} (1 : κ → ℝ) i) = Fintype.card κ := by
      calc
        (∑ i : κ, Set.indicator {i | p i} (1 : κ → ℝ) i) = ∑ _i : κ, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Set.indicator_of_mem (s := {i | p i}) (h i), Pi.one_apply]
        _ = Fintype.card κ := by simp
    unfold avgIndicator
    rw [hsum, inv_mul_cancel₀ hpos.ne']

end IndicatorAvg

variable {κ α : Type*} [Fintype κ] [Preorder α]

/-- The empirical attainment function (EAF) of a finite family of approximation sets
`S : κ → Set α`, giving the fraction of runs `i : κ` that attain `y`. -/
noncomputable def empiricalAttainment (S : κ → Set α) (y : α) : ℝ :=
  ((Fintype.card κ : ℝ)⁻¹) * ∑ i : κ, Set.indicator {i | Attains (S i) y} (1 : κ → ℝ) i

private lemma empiricalAttainment_eq_avgIndicator (S : κ → Set α) (y : α) :
    empiricalAttainment S y = avgIndicator fun i ↦ Attains (S i) y :=
  rfl

/-- Evaluation of `PaperLib.Optimization.Multiobjective.empiricalAttainment` at a target `y`. -/
theorem empiricalAttainment_apply (S : κ → Set α) (y : α) :
    empiricalAttainment S y =
      ((Fintype.card κ : ℝ)⁻¹) *
        ∑ i : κ, Set.indicator {i | Attains (S i) y} (1 : κ → ℝ) i := by
  rfl

/-- Over an empty run index type, the empirical attainment function is `0`. -/
@[simp]
theorem empiricalAttainment_of_isEmpty [IsEmpty κ] (S : κ → Set α) (y : α) :
    empiricalAttainment S y = 0 := by
  rw [empiricalAttainment_eq_avgIndicator]
  exact avgIndicator_of_isEmpty _

/-- The empirical attainment function of identically empty approximation sets is `0`. -/
@[simp]
theorem empiricalAttainment_const_empty (y : α) :
    empiricalAttainment (fun _ : κ ↦ (∅ : Set α)) y = 0 := by
  rw [empiricalAttainment_eq_avgIndicator, avgIndicator_eq_zero_iff]
  exact fun _ ↦ attains_empty y

/-- Over a nonempty run index type, the empirical attainment function of identically universal sets
is `1`. -/
@[simp]
theorem empiricalAttainment_const_univ [Nonempty κ] (y : α) :
    empiricalAttainment (fun _ : κ ↦ (Set.univ : Set α)) y = 1 := by
  rw [empiricalAttainment_eq_avgIndicator, avgIndicator_eq_one_iff]
  exact fun _ ↦ attains_univ y

/-- The empirical attainment function is always nonnegative. -/
theorem empiricalAttainment_nonneg (S : κ → Set α) (y : α) :
    0 ≤ empiricalAttainment S y := by
  rw [empiricalAttainment_eq_avgIndicator]
  exact avgIndicator_nonneg _

/-- The empirical attainment function never exceeds `1`. -/
theorem empiricalAttainment_le_one (S : κ → Set α) (y : α) :
    empiricalAttainment S y ≤ 1 := by
  rw [empiricalAttainment_eq_avgIndicator]
  exact avgIndicator_le_one _

/-- The empirical attainment function is monotone in the target vector `y`. -/
@[gcongr]
theorem empiricalAttainment_mono (S : κ → Set α) {y₁ y₂ : α} (hy : y₁ ≤ y₂) :
    empiricalAttainment S y₁ ≤ empiricalAttainment S y₂ := by
  rw [empiricalAttainment_eq_avgIndicator, empiricalAttainment_eq_avgIndicator]
  exact avgIndicator_mono fun _ hi ↦ hi.mono hy

/-- The empirical attainment function is monotone with respect to pointwise inclusion of the
approximation sets `S i ⊆ T i`. -/
theorem empiricalAttainment_mono_subset {S T : κ → Set α} (hST : ∀ i, S i ⊆ T i) (y : α) :
    empiricalAttainment S y ≤ empiricalAttainment T y := by
  rw [empiricalAttainment_eq_avgIndicator, empiricalAttainment_eq_avgIndicator]
  exact avgIndicator_mono fun i hi ↦ hi.of_subset (hST i)

/-- Replacing each finite archive `A i` by its Pareto minimal set `paretoMinimalFinset (A i)`
leaves the empirical attainment function unchanged. -/
theorem empiricalAttainment_paretoMinimalFinset (A : κ → Finset α) (y : α) :
    empiricalAttainment (fun i ↦ (paretoMinimalFinset (A i) : Set α)) y =
      empiricalAttainment (fun i ↦ (A i : Set α)) y := by
  rw [empiricalAttainment_eq_avgIndicator, empiricalAttainment_eq_avgIndicator]
  exact avgIndicator_congr fun i ↦ attains_paretoMinimalFinset_iff (A i) y

/-- Re-indexing runs along an equivalence `e : κ' ≃ κ` preserves `empiricalAttainment`. -/
theorem empiricalAttainment_comp_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ)
    (S : κ → Set α) (y : α) :
    empiricalAttainment (S ∘ e) y = empiricalAttainment S y := by
  rw [empiricalAttainment_eq_avgIndicator, empiricalAttainment_eq_avgIndicator]
  exact avgIndicator_comp_equiv e fun i ↦ Attains (S i) y

/-- `empiricalAttainment S y = 0` iff no run `i : κ` attains `y`. -/
theorem empiricalAttainment_eq_zero_iff (S : κ → Set α) (y : α) :
    empiricalAttainment S y = 0 ↔ ∀ i, ¬ Attains (S i) y := by
  rw [empiricalAttainment_eq_avgIndicator]
  exact avgIndicator_eq_zero_iff _

/-- `0 < empiricalAttainment S y` iff at least one run `i : κ` attains `y`. -/
theorem empiricalAttainment_pos_iff (S : κ → Set α) (y : α) :
    0 < empiricalAttainment S y ↔ ∃ i, Attains (S i) y := by
  rw [empiricalAttainment_eq_avgIndicator]
  exact avgIndicator_pos_iff _

/-- For nonempty `κ`, `empiricalAttainment S y = 1` iff every run `i : κ` attains `y`. -/
theorem empiricalAttainment_eq_one_iff [Nonempty κ] (S : κ → Set α) (y : α) :
    empiricalAttainment S y = 1 ↔ ∀ i, Attains (S i) y := by
  rw [empiricalAttainment_eq_avgIndicator]
  exact avgIndicator_eq_one_iff _

/-- The second-order empirical attainment function of a finite family of approximation sets
`S : κ → Set α`, measuring the fraction of runs that attain both `y₁` and `y₂`. -/
noncomputable def secondOrderAttainment (S : κ → Set α) (y₁ y₂ : α) : ℝ :=
  ((Fintype.card κ : ℝ)⁻¹) *
    ∑ i : κ, Set.indicator {i | Attains (S i) y₁ ∧ Attains (S i) y₂} (1 : κ → ℝ) i

private lemma secondOrderAttainment_eq_avgIndicator (S : κ → Set α) (y₁ y₂ : α) :
    secondOrderAttainment S y₁ y₂ = avgIndicator fun i ↦ Attains (S i) y₁ ∧ Attains (S i) y₂ :=
  rfl

/-- Evaluation of `PaperLib.Optimization.Multiobjective.secondOrderAttainment`. -/
theorem secondOrderAttainment_apply (S : κ → Set α) (y₁ y₂ : α) :
    secondOrderAttainment S y₁ y₂ =
      ((Fintype.card κ : ℝ)⁻¹) *
        ∑ i : κ, Set.indicator {i | Attains (S i) y₁ ∧ Attains (S i) y₂} (1 : κ → ℝ) i := by
  rfl

/-- Over an empty run index type, the second-order empirical attainment function is `0`. -/
@[simp]
theorem secondOrderAttainment_of_isEmpty [IsEmpty κ] (S : κ → Set α) (y₁ y₂ : α) :
    secondOrderAttainment S y₁ y₂ = 0 := by
  rw [secondOrderAttainment_eq_avgIndicator]
  exact avgIndicator_of_isEmpty _

/-- Evaluating `secondOrderAttainment` on the diagonal `(y, y)` recovers `empiricalAttainment`. -/
@[simp]
theorem secondOrderAttainment_self (S : κ → Set α) (y : α) :
    secondOrderAttainment S y y = empiricalAttainment S y := by
  rw [secondOrderAttainment_eq_avgIndicator, empiricalAttainment_eq_avgIndicator]
  exact avgIndicator_congr fun _ ↦ and_self_iff

/-- The second-order empirical attainment function is symmetric in `(y₁, y₂)`. -/
theorem secondOrderAttainment_comm (S : κ → Set α) (y₁ y₂ : α) :
    secondOrderAttainment S y₁ y₂ = secondOrderAttainment S y₂ y₁ := by
  rw [secondOrderAttainment_eq_avgIndicator, secondOrderAttainment_eq_avgIndicator]
  exact avgIndicator_congr fun _ ↦ and_comm

/-- The second-order empirical attainment function is nonnegative. -/
theorem secondOrderAttainment_nonneg (S : κ → Set α) (y₁ y₂ : α) :
    0 ≤ secondOrderAttainment S y₁ y₂ := by
  rw [secondOrderAttainment_eq_avgIndicator]
  exact avgIndicator_nonneg _

/-- The second-order empirical attainment function never exceeds `1`. -/
theorem secondOrderAttainment_le_one (S : κ → Set α) (y₁ y₂ : α) :
    secondOrderAttainment S y₁ y₂ ≤ 1 := by
  rw [secondOrderAttainment_eq_avgIndicator]
  exact avgIndicator_le_one _

/-- Joint attainment is bounded above by marginal attainment at `y₁`. -/
theorem secondOrderAttainment_le_left (S : κ → Set α) (y₁ y₂ : α) :
    secondOrderAttainment S y₁ y₂ ≤ empiricalAttainment S y₁ := by
  rw [secondOrderAttainment_eq_avgIndicator, empiricalAttainment_eq_avgIndicator]
  exact avgIndicator_mono fun _ h ↦ h.1

/-- Joint attainment is bounded above by marginal attainment at `y₂`. -/
theorem secondOrderAttainment_le_right (S : κ → Set α) (y₁ y₂ : α) :
    secondOrderAttainment S y₁ y₂ ≤ empiricalAttainment S y₂ := by
  rw [secondOrderAttainment_eq_avgIndicator, empiricalAttainment_eq_avgIndicator]
  exact avgIndicator_mono fun _ h ↦ h.2

/-- Joint attainment is bounded above by
`min (empiricalAttainment S y₁) (empiricalAttainment S y₂)`. -/
theorem secondOrderAttainment_le_min (S : κ → Set α) (y₁ y₂ : α) :
    secondOrderAttainment S y₁ y₂ ≤ min (empiricalAttainment S y₁) (empiricalAttainment S y₂) :=
  le_min (secondOrderAttainment_le_left S y₁ y₂) (secondOrderAttainment_le_right S y₁ y₂)

/-- The second-order empirical attainment function is monotone in both target vectors. -/
@[gcongr]
theorem secondOrderAttainment_mono (S : κ → Set α) {y₁ y₁' y₂ y₂' : α}
    (hy₁ : y₁ ≤ y₁') (hy₂ : y₂ ≤ y₂') :
    secondOrderAttainment S y₁ y₂ ≤ secondOrderAttainment S y₁' y₂' := by
  rw [secondOrderAttainment_eq_avgIndicator, secondOrderAttainment_eq_avgIndicator]
  exact avgIndicator_mono fun _ h ↦ ⟨h.1.mono hy₁, h.2.mono hy₂⟩

/-- The second-order empirical attainment function is monotone with respect to pointwise inclusion
of the approximation sets `S i ⊆ T i`. -/
theorem secondOrderAttainment_mono_subset {S T : κ → Set α} (hST : ∀ i, S i ⊆ T i)
    (y₁ y₂ : α) :
    secondOrderAttainment S y₁ y₂ ≤ secondOrderAttainment T y₁ y₂ := by
  rw [secondOrderAttainment_eq_avgIndicator, secondOrderAttainment_eq_avgIndicator]
  exact avgIndicator_mono fun i h ↦ ⟨h.1.of_subset (hST i), h.2.of_subset (hST i)⟩

/-- When `y₁ ≤ y₂`, joint attainment of `(y₁, y₂)` reduces to attainment of `y₁`. -/
theorem secondOrderAttainment_eq_left_of_le (S : κ → Set α) {y₁ y₂ : α} (hy : y₁ ≤ y₂) :
    secondOrderAttainment S y₁ y₂ = empiricalAttainment S y₁ := by
  rw [secondOrderAttainment_eq_avgIndicator, empiricalAttainment_eq_avgIndicator]
  exact avgIndicator_congr fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.mono hy⟩⟩

/-- When `y₂ ≤ y₁`, joint attainment of `(y₁, y₂)` reduces to attainment of `y₂`. -/
theorem secondOrderAttainment_eq_right_of_le (S : κ → Set α) {y₁ y₂ : α} (hy : y₂ ≤ y₁) :
    secondOrderAttainment S y₁ y₂ = empiricalAttainment S y₂ := by
  rw [secondOrderAttainment_eq_avgIndicator, empiricalAttainment_eq_avgIndicator]
  exact avgIndicator_congr fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h.mono hy, h⟩⟩

/-- Replacing each finite archive `A i` by `paretoMinimalFinset (A i)` preserves
`secondOrderAttainment`. -/
theorem secondOrderAttainment_paretoMinimalFinset (A : κ → Finset α) (y₁ y₂ : α) :
    secondOrderAttainment (fun i ↦ (paretoMinimalFinset (A i) : Set α)) y₁ y₂ =
      secondOrderAttainment (fun i ↦ (A i : Set α)) y₁ y₂ := by
  rw [secondOrderAttainment_eq_avgIndicator, secondOrderAttainment_eq_avgIndicator]
  exact avgIndicator_congr fun i ↦
    and_congr (attains_paretoMinimalFinset_iff (A i) y₁)
      (attains_paretoMinimalFinset_iff (A i) y₂)

/-- Re-indexing runs along an equivalence `e : κ' ≃ κ` preserves `secondOrderAttainment`. -/
theorem secondOrderAttainment_comp_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ)
    (S : κ → Set α) (y₁ y₂ : α) :
    secondOrderAttainment (S ∘ e) y₁ y₂ = secondOrderAttainment S y₁ y₂ := by
  rw [secondOrderAttainment_eq_avgIndicator, secondOrderAttainment_eq_avgIndicator]
  exact avgIndicator_comp_equiv e fun i ↦ Attains (S i) y₁ ∧ Attains (S i) y₂

end EmpiricalAttainment

/-! ### Best-so-far trajectories and two-dimensional runtime-quality attainment -/

section BestSoFar

/-- Best-so-far objective value over the first `t` evaluations of a 0-indexed sequence
`v : ℕ → ℝ` (for `1 ≤ t`, the minimum of `v j` over `j ∈ Finset.range t`; `0` for `t = 0`). -/
noncomputable def bestSoFar (v : ℕ → ℝ) (t : ℕ) : ℝ :=
  if _ : 1 ≤ t then
    (Finset.range t).inf' (Finset.nonempty_range_iff.mpr (by omega)) v
  else
    0

/-- At budget `t = 0`, the totalized `bestSoFar` default value is `0`. -/
@[simp]
theorem bestSoFar_zero (v : ℕ → ℝ) : bestSoFar v 0 = 0 := by
  simp [bestSoFar]

/-- Evaluation of `bestSoFar v t` as a `Finset.inf'` over `Finset.range t` when `1 ≤ t`. -/
theorem bestSoFar_eq_inf' (v : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    bestSoFar v t =
      (Finset.range t).inf' (Finset.nonempty_range_iff.mpr (by omega)) v := by
  unfold bestSoFar
  split_ifs
  rfl

/-- After a single evaluation (`t = 1`), the best-so-far value is `v 0`. -/
@[simp]
theorem bestSoFar_one (v : ℕ → ℝ) : bestSoFar v 1 = v 0 := by
  simp [bestSoFar_eq_inf' v le_rfl]

/-- Recurrence for `bestSoFar` at `t + 1` when `1 ≤ t`. -/
theorem bestSoFar_succ (v : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    bestSoFar v (t + 1) = min (bestSoFar v t) (v t) := by
  rw [bestSoFar_eq_inf' v (by omega), bestSoFar_eq_inf' v ht]
  simp only [Finset.range_add_one]
  rw [Finset.inf'_insert, min_comm]

/-- For every index `j < t`, `bestSoFar v t ≤ v j`. -/
theorem bestSoFar_le_of_lt (v : ℕ → ℝ) {j t : ℕ} (hjt : j < t) :
    bestSoFar v t ≤ v j := by
  rw [bestSoFar_eq_inf' v (by omega)]
  exact Finset.inf'_le v (Finset.mem_range.mpr hjt)

/-- Lower-bound characterization for `bestSoFar v t` when `1 ≤ t`. -/
theorem le_bestSoFar_iff (v : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) (z : ℝ) :
    z ≤ bestSoFar v t ↔ ∀ j < t, z ≤ v j := by
  rw [bestSoFar_eq_inf' v ht, Finset.le_inf'_iff]
  simp only [Finset.mem_range]

/-- `bestSoFar v` is antitone on positive evaluation budgets `1 ≤ t₁ ≤ t₂`. -/
theorem bestSoFar_antitone (v : ℕ → ℝ) {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht : t₁ ≤ t₂) :
    bestSoFar v t₂ ≤ bestSoFar v t₁ := by
  rw [bestSoFar_eq_inf' v (ht₁.trans ht), bestSoFar_eq_inf' v ht₁]
  refine Finset.inf'_mono v (Finset.range_mono ht) (Finset.nonempty_range_iff.mpr ?_)
  omega

/-- The two-dimensional runtime-quality trace `{(t, bestSoFar v t) | 1 ≤ t ≤ tMax}` in
`ℝ × ℝ` associated with a single-objective evaluation sequence `v` up to budget `tMax`. -/
def trajectoryGraph (v : ℕ → ℝ) (tMax : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ t : ℕ, 1 ≤ t ∧ t ≤ tMax ∧ p = ((t : ℝ), bestSoFar v t)}

/-- Membership characterization for `PaperLib.Optimization.Multiobjective.trajectoryGraph`. -/
theorem mem_trajectoryGraph_iff (v : ℕ → ℝ) (tMax : ℕ) (p : ℝ × ℝ) :
    p ∈ trajectoryGraph v tMax ↔ ∃ t : ℕ, 1 ≤ t ∧ t ≤ tMax ∧ p = ((t : ℝ), bestSoFar v t) :=
  Iff.rfl

/-- Every point `((t : ℝ), bestSoFar v t)` with `1 ≤ t ≤ tMax` belongs to
`trajectoryGraph v tMax`. -/
theorem mk_mem_trajectoryGraph (v : ℕ → ℝ) {t tMax : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ tMax) :
    ((t : ℝ), bestSoFar v t) ∈ trajectoryGraph v tMax :=
  ⟨t, ht₁, ht₂, rfl⟩

/-- At zero horizon `tMax = 0`, `trajectoryGraph v 0` is empty. -/
@[simp]
theorem trajectoryGraph_zero (v : ℕ → ℝ) : trajectoryGraph v 0 = ∅ := by
  ext p
  simp only [mem_trajectoryGraph_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro t ht₁ ht₂
  omega

/-- Increasing the horizon enlarges `trajectoryGraph`. -/
@[gcongr]
theorem trajectoryGraph_mono (v : ℕ → ℝ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    trajectoryGraph v t₁ ⊆ trajectoryGraph v t₂ := by
  rintro p ⟨t, ht₁, ht₂, rfl⟩
  exact ⟨t, ht₁, ht₂.trans ht, rfl⟩

/-- For any integer budget `1 ≤ t ≤ tMax` and quality value `z : ℝ`, the two-dimensional
trace `trajectoryGraph v tMax` attains `(t, z)` if and only if `bestSoFar v t ≤ z`. -/
theorem attains_trajectoryGraph_iff (v : ℕ → ℝ) {t tMax : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ tMax) (z : ℝ) :
    Attains (trajectoryGraph v tMax) ((t : ℝ), z) ↔ bestSoFar v t ≤ z := by
  constructor
  · rintro ⟨p, ⟨t', ht'₁, ht'₂, rfl⟩, hp⟩
    have htime : (t' : ℝ) ≤ (t : ℝ) := hp.1
    have hval : bestSoFar v t' ≤ z := hp.2
    have ht't : t' ≤ t := Nat.cast_le.mp htime
    exact (bestSoFar_antitone v ht'₁ ht't).trans hval
  · intro hvz
    exact ⟨((t : ℝ), bestSoFar v t), mk_mem_trajectoryGraph v ht₁ ht₂, ⟨le_rfl, hvz⟩⟩

/-- For any integer budget `1 ≤ t ≤ tMax`, evaluating the two-dimensional EAF of the
trajectory graphs `trajectoryGraph (v i) tMax` at `((t : ℝ), z)` coincides with the
fraction of runs satisfying `bestSoFar (v i) t ≤ z`. -/
theorem empiricalAttainment_trajectoryGraph {κ : Type*} [Fintype κ] (v : κ → ℕ → ℝ)
    {t tMax : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ tMax) (z : ℝ) :
    empiricalAttainment (fun i ↦ trajectoryGraph (v i) tMax) ((t : ℝ), z) =
      ((Fintype.card κ : ℝ)⁻¹) *
        ∑ i : κ, Set.indicator {i | bestSoFar (v i) t ≤ z} (1 : κ → ℝ) i := by
  simp only [empiricalAttainment_apply, attains_trajectoryGraph_iff _ ht₁ ht₂]

end BestSoFar

/-! ### Sanity witnesses -/

section Examples

-- Two-point Pareto front attainment and empirical attainment bounds over `Fin 2`.
example :
    Attains ({((1 : ℝ), (2 : ℝ)), ((4 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)) (2, 3) ∧
      ¬ Attains ({((2 : ℝ), (3 : ℝ)), ((3 : ℝ), (2 : ℝ))} : Set (ℝ × ℝ)) (1, 5) ∧
        0 < empiricalAttainment
          (fun i : Fin 2 ↦ if i = 0 then {((1 : ℝ), (2 : ℝ))} else {((5 : ℝ), (5 : ℝ))})
          (2, 3) := by
  refine ⟨⟨((1 : ℝ), (2 : ℝ)), Set.mem_insert _ _, ⟨by norm_num, by norm_num⟩⟩, ?_, ?_⟩
  · rintro ⟨s, hs, hle⟩
    rcases hs with rfl | rfl
    · have : (2 : ℝ) ≤ 1 := hle.1
      norm_num at this
    · have : (3 : ℝ) ≤ 1 := hle.1
      norm_num at this
  · rw [empiricalAttainment_pos_iff]
    refine ⟨0, ?_⟩
    simp only [↓reduceIte, attains_singleton_iff]
    exact ⟨by norm_num, by norm_num⟩

-- Non-trivial best-so-far trajectory reduction witness on a decreasing sequence.
example :
    bestSoFar (fun n : ℕ ↦ (3 - n : ℝ)) 2 = 2 ∧
      Attains (trajectoryGraph (fun n : ℕ ↦ (3 - n : ℝ)) 3) (((2 : ℕ) : ℝ), 2.5) := by
  have h2 : bestSoFar (fun n : ℕ ↦ (3 - n : ℝ)) 2 = 2 := by
    rw [bestSoFar_succ _ (by omega), bestSoFar_one]
    norm_num
  refine ⟨h2, (attains_trajectoryGraph_iff _ (t := 2) (tMax := 3) (by omega) (by omega) 2.5).mpr ?_⟩
  linarith

end Examples

end PaperLib.Optimization.Multiobjective
