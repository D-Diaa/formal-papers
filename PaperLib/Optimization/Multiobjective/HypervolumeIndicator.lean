module

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Non-Dominated Sorting and the Hypervolume Indicator

This module develops finite Pareto minimal sets over arbitrary preorders, Deb's NSGA-II
non-dominated sorting front hierarchy, and the Lebesgue dominated hypervolume indicator on
`ι → ℝ` in `namespace PaperLib.Optimization.Multiobjective`:

- **Finite Pareto minimal sets (`paretoMinimalFinset`)**: classical `DecidableRel`-free filtering
  of non-dominated elements of `A : Finset β` over `[Preorder β]`, partial-order characterization,
  external stability (`exists_mem_paretoMinimalFinset_le`, `exists_mem_paretoMinimalFinset_lt`),
  nonemptiness equivalence, idempotence, and exact bridge to `Multiobjective.IsEfficient` on
  `P.image J`.
- **Deb's NSGA-II non-dominated sorting (`remainingAfterFronts`, `nonDominatedFront`)**:
  iterated peeling of Pareto minimal fronts without `[DecidableEq β]`, pairwise disjointness across
  front ranks, strict cardinality descent and residual cardinality bound
  (`card_remainingAfterFronts_le_sub`), vanishing beyond `A.card`, partition of `A` into
  `Finset.range A.card` fronts, and strict inter-front dominance
  (`exists_mem_prev_nonDominatedFront_lt`, `exists_mem_nonDominatedFront_lt_of_lt`).
- **Lebesgue dominated hypervolume indicator (`dominatedBox`, `dominatedRegion`, `hypervolume`)**:
  reference-bounded dominated boxes and finite unions in `ι → ℝ`, measurability, closedness,
  compactness, exact box and singleton Lebesgue volumes, finite-subadditivity bounds, positivity
  characterization (`hypervolume_singleton_pos_iff`), finiteness `< ⊤`, Pareto-front reduction
  invariance (`hypervolume_paretoMinimalFinset`), set-dominance and reference-point monotonicity,
  strict Pareto compliance (`hypervolume_lt_of_forall_exists_le_and_strict`), two-point
  inclusion-exclusion (`hypervolume_pair_eq_add_sub_sup`), planar `Fin 2 → ℝ` formulas, and
  explicit planar and non-convex front benchmarks.

## Main declarations

- `PaperLib.Optimization.Multiobjective.paretoMinimalFinset`,
  `PaperLib.Optimization.Multiobjective.mem_paretoMinimalFinset_iff`,
  `PaperLib.Optimization.Multiobjective.mem_paretoMinimalFinset_iff_eq_of_le`,
  `PaperLib.Optimization.Multiobjective.exists_mem_paretoMinimalFinset_le`,
  `PaperLib.Optimization.Multiobjective.exists_mem_paretoMinimalFinset_lt`,
  `PaperLib.Optimization.Multiobjective.paretoMinimalFinset_nonempty_iff`,
  `PaperLib.Optimization.Multiobjective.paretoMinimalFinset_idem`,
  `PaperLib.Optimization.Multiobjective.mem_paretoMinimalFinset_image_iff`.
- `PaperLib.Optimization.Multiobjective.remainingAfterFronts`,
  `PaperLib.Optimization.Multiobjective.nonDominatedFront`,
  `PaperLib.Optimization.Multiobjective.disjoint_nonDominatedFront`,
  `PaperLib.Optimization.Multiobjective.card_remainingAfterFronts_succ_lt`,
  `PaperLib.Optimization.Multiobjective.card_remainingAfterFronts_le_sub`,
  `PaperLib.Optimization.Multiobjective.remainingAfterFronts_eq_empty_of_card_le`,
  `PaperLib.Optimization.Multiobjective.nonDominatedFront_eq_empty_of_card_le`,
  `PaperLib.Optimization.Multiobjective.biUnion_range_nonDominatedFront`,
  `PaperLib.Optimization.Multiobjective.exists_mem_prev_nonDominatedFront_lt`,
  `PaperLib.Optimization.Multiobjective.exists_mem_nonDominatedFront_lt_of_lt`.
- `PaperLib.Optimization.Multiobjective.dominatedBox`,
  `PaperLib.Optimization.Multiobjective.dominatedRegion`,
  `PaperLib.Optimization.Multiobjective.hypervolume`,
  `PaperLib.Optimization.Multiobjective.volume_dominatedRegion_lt_top`,
  `PaperLib.Optimization.Multiobjective.hypervolume_le_sum_singleton`,
  `PaperLib.Optimization.Multiobjective.hypervolume_le_sum_prod_max`,
  `PaperLib.Optimization.Multiobjective.hypervolume_singleton`,
  `PaperLib.Optimization.Multiobjective.hypervolume_singleton_pos_iff`,
  `PaperLib.Optimization.Multiobjective.hypervolume_paretoMinimalFinset`,
  `PaperLib.Optimization.Multiobjective.hypervolume_le_of_forall_exists_le`,
  `PaperLib.Optimization.Multiobjective.hypervolume_lt_of_forall_exists_le_and_strict`,
  `PaperLib.Optimization.Multiobjective.hypervolume_pair_eq_add_sub_sup`,
  `PaperLib.Optimization.Multiobjective.hypervolume_planar_pair_fin_two`,
  `PaperLib.Optimization.Multiobjective.hypervolume_planar_triple_fin_two`,
  `PaperLib.Optimization.Multiobjective.hypervolume_nonconvex_pair_lt_triple_fin_two`,
  `PaperLib.Optimization.Multiobjective.hypervolume_planarFrontTwo`,
  `PaperLib.Optimization.Multiobjective.hypervolume_planarFrontTwo_lt_planarFrontThree`.
-/

public section

namespace PaperLib.Optimization.Multiobjective

open _root_.Multiobjective (IsEfficient isEfficient_iff)

/-! ### Finite Pareto minimal sets -/

section ParetoMinimalFinset

section Preorder

variable {β : Type*} [Preorder β]

/-- The Pareto minimal (non-dominated) subset of a finite set `A` in a preorder, consisting of
all `y ∈ A` for which no `x ∈ A` satisfies `x < y`. -/
@[expose] noncomputable def paretoMinimalFinset (A : Finset β) : Finset β :=
  @Finset.filter β (fun y ↦ ¬ ∃ x ∈ A, x < y) (fun _ ↦ Classical.propDecidable _) A

/-- Definitional equality for `PaperLib.Optimization.Multiobjective.paretoMinimalFinset`. -/
theorem paretoMinimalFinset_def (A : Finset β) :
    paretoMinimalFinset A =
      @Finset.filter β (fun y ↦ ¬ ∃ x ∈ A, x < y) (fun _ ↦ Classical.propDecidable _) A :=
  rfl

/-- Membership in `paretoMinimalFinset A` holds iff `y ∈ A` and no `x ∈ A` satisfies `x < y`. -/
@[grind =]
theorem mem_paretoMinimalFinset_iff {A : Finset β} {y : β} :
    y ∈ paretoMinimalFinset A ↔ y ∈ A ∧ ∀ x ∈ A, ¬ x < y := by
  simp only [paretoMinimalFinset, Finset.mem_filter, not_exists, not_and]

/-- `paretoMinimalFinset A` is a subset of `A`. -/
theorem paretoMinimalFinset_subset (A : Finset β) : paretoMinimalFinset A ⊆ A :=
  fun _ hy ↦ (mem_paretoMinimalFinset_iff.mp hy).1

/-- The Pareto minimal subset of the empty `Finset` is empty. -/
@[simp, grind =]
theorem paretoMinimalFinset_empty : paretoMinimalFinset (∅ : Finset β) = ∅ := by
  ext y
  simp [mem_paretoMinimalFinset_iff]

/-- The Pareto minimal subset of a singleton `{y}` is `{y}`. -/
@[simp]
theorem paretoMinimalFinset_singleton (y : β) : paretoMinimalFinset {y} = {y} := by
  ext x
  simp only [mem_paretoMinimalFinset_iff, Finset.mem_singleton, forall_eq, and_iff_left_iff_imp]
  rintro rfl
  exact lt_irrefl _

/-- External stability of `paretoMinimalFinset`: every `y ∈ A` is bounded below by at least one
Pareto minimal element `x ∈ paretoMinimalFinset A`. -/
theorem exists_mem_paretoMinimalFinset_le {A : Finset β} {y : β} (hy : y ∈ A) :
    ∃ x ∈ paretoMinimalFinset A, x ≤ y := by
  classical
  suffices ∀ n : ℕ, ∀ z ∈ A, (A.filter (· ≤ z)).card ≤ n →
      ∃ x ∈ paretoMinimalFinset A, x ≤ z from
    this (A.filter (· ≤ y)).card y hy le_rfl
  intro n
  induction n with
  | zero =>
      intro z hz hcard
      exact absurd (Nat.le_zero.mp hcard)
        (Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨hz, le_rfl⟩))
  | succ n ih =>
      intro z hz hcard
      by_cases hmin : z ∈ paretoMinimalFinset A
      · exact ⟨z, hmin, le_rfl⟩
      · rw [mem_paretoMinimalFinset_iff, not_and_or] at hmin
        rcases hmin with hnot | hnot_all
        · exact absurd hz hnot
        · push Not at hnot_all
          obtain ⟨w, hw, hwz⟩ := hnot_all
          have hssub : A.filter (· ≤ w) ⊂ A.filter (· ≤ z) := by
            refine ⟨fun u hu ↦ ?_, fun hsub ↦ ?_⟩
            · rw [Finset.mem_filter] at hu ⊢
              exact ⟨hu.1, hu.2.trans hwz.le⟩
            · have hz_in := hsub (Finset.mem_filter.mpr ⟨hz, le_rfl⟩)
              exact not_le_of_gt hwz (Finset.mem_filter.mp hz_in).2
          have hlt := (Finset.card_lt_card hssub).trans_le hcard
          obtain ⟨x, hx, hxw⟩ := ih w hw (Nat.le_of_lt_succ hlt)
          exact ⟨x, hx, hxw.trans hwz.le⟩

/-- Strict external stability of `paretoMinimalFinset`: every element `y ∈ A` not belonging to
`paretoMinimalFinset A` is strictly dominated by at least one `x ∈ paretoMinimalFinset A`. -/
theorem exists_mem_paretoMinimalFinset_lt {A : Finset β} {y : β} (hy : y ∈ A)
    (hy_not : y ∉ paretoMinimalFinset A) :
    ∃ x ∈ paretoMinimalFinset A, x < y := by
  rw [mem_paretoMinimalFinset_iff, not_and_or] at hy_not
  rcases hy_not with hnot | hnot_all
  · exact absurd hy hnot
  · push Not at hnot_all
    obtain ⟨z, hz, hzy⟩ := hnot_all
    obtain ⟨x, hx, hxz⟩ := exists_mem_paretoMinimalFinset_le hz
    exact ⟨x, hx, lt_of_le_of_lt hxz hzy⟩

/-- `paretoMinimalFinset A` is nonempty if and only if `A` is nonempty. -/
@[simp]
theorem paretoMinimalFinset_nonempty_iff {A : Finset β} :
    (paretoMinimalFinset A).Nonempty ↔ A.Nonempty :=
  ⟨fun h ↦ h.mono (paretoMinimalFinset_subset A),
    fun ⟨_, hy⟩ ↦ let ⟨x, hx, _⟩ := exists_mem_paretoMinimalFinset_le hy; ⟨x, hx⟩⟩

/-- `paretoMinimalFinset A` is empty if and only if `A` is empty. -/
@[simp]
theorem paretoMinimalFinset_eq_empty_iff {A : Finset β} :
    paretoMinimalFinset A = ∅ ↔ A = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty, paretoMinimalFinset_nonempty_iff,
    Finset.not_nonempty_iff_eq_empty]

/-- Idempotence of `paretoMinimalFinset`. -/
@[simp, grind =]
theorem paretoMinimalFinset_idem (A : Finset β) :
    paretoMinimalFinset (paretoMinimalFinset A) = paretoMinimalFinset A := by
  ext y
  simp only [mem_paretoMinimalFinset_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun x hx ↦ h.2 x hx.1⟩⟩

end Preorder

section PartialOrder

variable {β : Type*} [PartialOrder β]

/-- Over `[PartialOrder β]`, `y ∈ paretoMinimalFinset A` iff `y ∈ A` and every `x ∈ A` with
`x ≤ y` equals `y`. -/
theorem mem_paretoMinimalFinset_iff_eq_of_le {A : Finset β} {y : β} :
    y ∈ paretoMinimalFinset A ↔ y ∈ A ∧ ∀ x ∈ A, x ≤ y → x = y := by
  simp only [mem_paretoMinimalFinset_iff, lt_iff_le_and_ne, not_and, not_ne_iff]

end PartialOrder

section EfficiencyBridge

variable {U ι α : Type*} [Preorder α] [DecidableEq (ι → α)]

/-- An objective vector `y` belongs to `paretoMinimalFinset (P.image J)` if and only if `y = J u`
for some Pareto-efficient decision `u ∈ P` on `(↑P : Set U)`. -/
theorem mem_paretoMinimalFinset_image_iff {P : Finset U} {J : U → ι → α} {y : ι → α} :
    y ∈ paretoMinimalFinset (P.image J) ↔
      ∃ u ∈ P, IsEfficient (↑P : Set U) J u ∧ J u = y := by
  simp only [mem_paretoMinimalFinset_iff, Finset.mem_image, isEfficient_iff, Finset.mem_coe]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hmin⟩
    exact ⟨u, hu, ⟨hu, fun v hv ↦ hmin (J v) ⟨v, hv, rfl⟩⟩, rfl⟩
  · rintro ⟨u, hu, ⟨_, heff⟩, rfl⟩
    refine ⟨⟨u, hu, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact heff v hv

/-- For a decision `u ∈ P`, Pareto efficiency on `(↑P : Set U)` is equivalent to membership of
`J u` in `paretoMinimalFinset (P.image J)`. -/
theorem isEfficient_coe_iff_mem_paretoMinimalFinset_image {P : Finset U} {J : U → ι → α} {u : U}
    (hu : u ∈ P) :
    IsEfficient (↑P : Set U) J u ↔ J u ∈ paretoMinimalFinset (P.image J) := by
  rw [mem_paretoMinimalFinset_image_iff]
  refine ⟨fun h ↦ ⟨u, hu, h, rfl⟩, ?_⟩
  rintro ⟨u', _, heff, hJu⟩
  rw [isEfficient_iff] at heff ⊢
  exact ⟨hu, fun v hv ↦ hJu ▸ heff.2 v hv⟩

end EfficiencyBridge

end ParetoMinimalFinset

/-! ### Deb's NSGA-II non-dominated sorting fronts -/

section NonDominatedSorting

variable {β : Type*} [Preorder β]

/-- Remainder of `A` after peeling the first `k` non-dominated fronts: `0 ↦ A` and
`k + 1 ↦ remainingAfterFronts A k \ paretoMinimalFinset (remainingAfterFronts A k)`. -/
@[expose] noncomputable def remainingAfterFronts (A : Finset β) : ℕ → Finset β
  | 0 => A
  | k + 1 =>
      @SDiff.sdiff (Finset β) (@Finset.instSDiff β (Classical.decEq β))
        (remainingAfterFronts A k) (paretoMinimalFinset (remainingAfterFronts A k))

/-- At step `0`, no fronts have been peeled from `A`. -/
@[simp, grind =]
theorem remainingAfterFronts_zero (A : Finset β) : remainingAfterFronts A 0 = A :=
  rfl

/-- Set-difference recurrence for `remainingAfterFronts` when `[DecidableEq β]` is available. -/
theorem remainingAfterFronts_succ [DecidableEq β] (A : Finset β) (k : ℕ) :
    remainingAfterFronts A (k + 1) =
      remainingAfterFronts A k \ paretoMinimalFinset (remainingAfterFronts A k) := by
  simp only [remainingAfterFronts]
  congr!

/-- The `k`-th non-dominated Pareto front in Deb's NSGA-II non-dominated sorting of `A`. -/
@[expose] noncomputable def nonDominatedFront (A : Finset β) (k : ℕ) : Finset β :=
  paretoMinimalFinset (remainingAfterFronts A k)

/-- Definitional equality for `PaperLib.Optimization.Multiobjective.nonDominatedFront`. -/
theorem nonDominatedFront_def (A : Finset β) (k : ℕ) :
    nonDominatedFront A k = paretoMinimalFinset (remainingAfterFronts A k) :=
  rfl

/-- The `0`-th non-dominated front of `A` is `paretoMinimalFinset A`. -/
@[simp, grind =]
theorem nonDominatedFront_zero (A : Finset β) :
    nonDominatedFront A 0 = paretoMinimalFinset A :=
  rfl

/-- Membership recurrence for `remainingAfterFronts A (k + 1)`. -/
@[simp, grind =]
theorem mem_remainingAfterFronts_succ_iff {A : Finset β} {k : ℕ} {y : β} :
    y ∈ remainingAfterFronts A (k + 1) ↔
      y ∈ remainingAfterFronts A k ∧ y ∉ nonDominatedFront A k := by
  classical
  rw [remainingAfterFronts_succ, Finset.mem_sdiff, nonDominatedFront_def]

/-- Each step of non-dominated sorting shrinks the remaining set. -/
theorem remainingAfterFronts_succ_subset (A : Finset β) (k : ℕ) :
    remainingAfterFronts A (k + 1) ⊆ remainingAfterFronts A k :=
  fun _ hy ↦ (mem_remainingAfterFronts_succ_iff.mp hy).1

/-- `remainingAfterFronts A` is antitone in the front index `k`. -/
theorem remainingAfterFronts_antitone (A : Finset β) : Antitone (remainingAfterFronts A) :=
  antitone_nat_of_succ_le (remainingAfterFronts_succ_subset A)

/-- For every `k : ℕ`, `remainingAfterFronts A k` is a subset of `A`. -/
theorem remainingAfterFronts_subset (A : Finset β) (k : ℕ) : remainingAfterFronts A k ⊆ A :=
  remainingAfterFronts_antitone A (Nat.zero_le k)

/-- The `k`-th non-dominated front is contained in `remainingAfterFronts A k`. -/
theorem nonDominatedFront_subset_remainingAfterFronts (A : Finset β) (k : ℕ) :
    nonDominatedFront A k ⊆ remainingAfterFronts A k :=
  paretoMinimalFinset_subset _

/-- Every non-dominated front `nonDominatedFront A k` is a subset of `A`. -/
theorem nonDominatedFront_subset (A : Finset β) (k : ℕ) : nonDominatedFront A k ⊆ A :=
  (nonDominatedFront_subset_remainingAfterFronts A k).trans (remainingAfterFronts_subset A k)

private lemma disjoint_nonDominatedFront_of_lt {A : Finset β} {k₁ k₂ : ℕ} (h : k₁ < k₂) :
    Disjoint (nonDominatedFront A k₁) (nonDominatedFront A k₂) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  have hy_rem : y ∈ remainingAfterFronts A (k₁ + 1) :=
    remainingAfterFronts_antitone A h (nonDominatedFront_subset_remainingAfterFronts A k₂ hy₂)
  exact (mem_remainingAfterFronts_succ_iff.mp hy_rem).2 hy₁

/-- Distinct non-dominated fronts of `A` are pairwise disjoint. -/
theorem disjoint_nonDominatedFront {A : Finset β} {k₁ k₂ : ℕ} (h : k₁ ≠ k₂) :
    Disjoint (nonDominatedFront A k₁) (nonDominatedFront A k₂) := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact disjoint_nonDominatedFront_of_lt hlt
  · exact absurd rfl h
  · exact (disjoint_nonDominatedFront_of_lt hgt).symm

/-- Whenever `remainingAfterFronts A k` is nonempty, peeling its Pareto minimal front strictly
decreases cardinality. -/
theorem card_remainingAfterFronts_succ_lt {A : Finset β} {k : ℕ}
    (h : (remainingAfterFronts A k).Nonempty) :
    (remainingAfterFronts A (k + 1)).card < (remainingAfterFronts A k).card := by
  obtain ⟨x, hx⟩ := paretoMinimalFinset_nonempty_iff.mpr h
  refine Finset.card_lt_card ⟨remainingAfterFronts_succ_subset A k, fun hsub ↦ ?_⟩
  have hx_rem : x ∈ remainingAfterFronts A (k + 1) :=
    hsub (paretoMinimalFinset_subset _ hx)
  exact (mem_remainingAfterFronts_succ_iff.mp hx_rem).2 hx

/-- Residual cardinality bound: after `k` steps of non-dominated sorting, at most `A.card - k`
elements remain in `remainingAfterFronts A k`. -/
theorem card_remainingAfterFronts_le_sub (A : Finset β) (k : ℕ) :
    (remainingAfterFronts A k).card ≤ A.card - k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rcases (remainingAfterFronts A k).eq_empty_or_nonempty with hemp | hne
      · have hsub : remainingAfterFronts A (k + 1) ⊆ ∅ :=
          hemp ▸ remainingAfterFronts_succ_subset A k
        simp [Finset.subset_empty.mp hsub]
      · have hlt := card_remainingAfterFronts_succ_lt hne
        omega

/-- Once `A.card ≤ k`, all elements of `A` have been assigned to earlier fronts and
`remainingAfterFronts A k = ∅`. -/
theorem remainingAfterFronts_eq_empty_of_card_le {A : Finset β} {k : ℕ} (hk : A.card ≤ k) :
    remainingAfterFronts A k = ∅ := by
  have hle := card_remainingAfterFronts_le_sub A k
  rw [Nat.sub_eq_zero_of_le hk, Nat.le_zero] at hle
  exact Finset.card_eq_zero.mp hle

/-- All fronts of index `k ≥ A.card` are empty. -/
theorem nonDominatedFront_eq_empty_of_card_le {A : Finset β} {k : ℕ} (hk : A.card ≤ k) :
    nonDominatedFront A k = ∅ := by
  rw [nonDominatedFront_def, remainingAfterFronts_eq_empty_of_card_le hk, paretoMinimalFinset_empty]

private lemma mem_remainingAfterFronts_or_exists_mem_nonDominatedFront {A : Finset β} {y : β}
    (hy : y ∈ A) :
    ∀ n : ℕ, y ∈ remainingAfterFronts A n ∨ ∃ k < n, y ∈ nonDominatedFront A k
  | 0 => Or.inl hy
  | n + 1 => by
      rcases mem_remainingAfterFronts_or_exists_mem_nonDominatedFront hy n with hrem | ⟨k, hk, hmem⟩
      · by_cases hfront : y ∈ nonDominatedFront A n
        · exact Or.inr ⟨n, Nat.lt_succ_self n, hfront⟩
        · exact Or.inl (mem_remainingAfterFronts_succ_iff.mpr ⟨hrem, hfront⟩)
      · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, hmem⟩

/-- An element belongs to `A` if and only if it belongs to `nonDominatedFront A k` for some
`k < A.card`. -/
theorem mem_iff_exists_mem_nonDominatedFront {A : Finset β} {y : β} :
    y ∈ A ↔ ∃ k < A.card, y ∈ nonDominatedFront A k := by
  refine ⟨fun hy ↦ ?_, ?_⟩
  · rcases mem_remainingAfterFronts_or_exists_mem_nonDominatedFront hy A.card with hrem | hex
    · rw [remainingAfterFronts_eq_empty_of_card_le le_rfl] at hrem
      exact absurd hrem (Finset.notMem_empty y)
    · exact hex
  · rintro ⟨k, _, hy⟩
    exact nonDominatedFront_subset A k hy

/-- Deb's non-dominated fronts over `Finset.range A.card` partition `A`. -/
theorem biUnion_range_nonDominatedFront [DecidableEq β] (A : Finset β) :
    (Finset.range A.card).biUnion (nonDominatedFront A) = A := by
  ext y
  rw [Finset.mem_biUnion]
  simp only [Finset.mem_range]
  exact mem_iff_exists_mem_nonDominatedFront.symm

/-- The cardinalities of the first `A.card` non-dominated fronts sum to `A.card`. -/
theorem sum_card_nonDominatedFront (A : Finset β) :
    ∑ k ∈ Finset.range A.card, (nonDominatedFront A k).card = A.card := by
  classical
  rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ disjoint_nonDominatedFront hne),
    biUnion_range_nonDominatedFront]

/-- Strict inter-front dominance: every element `y` in front `k + 1` is strictly dominated by at
least one element `x` in the preceding front `k`. -/
theorem exists_mem_prev_nonDominatedFront_lt {A : Finset β} {k : ℕ} {y : β}
    (hy : y ∈ nonDominatedFront A (k + 1)) :
    ∃ x ∈ nonDominatedFront A k, x < y := by
  have hy_succ : y ∈ remainingAfterFronts A (k + 1) :=
    nonDominatedFront_subset_remainingAfterFronts A (k + 1) hy
  obtain ⟨hy_rem, hy_not_front⟩ := mem_remainingAfterFronts_succ_iff.mp hy_succ
  exact exists_mem_paretoMinimalFinset_lt hy_rem hy_not_front

/-- General strict inter-front dominance: whenever `j < k`, every element `y` in front `k` is
strictly dominated by at least one element `x` in the earlier front `j`. -/
theorem exists_mem_nonDominatedFront_lt_of_lt {A : Finset β} {j k : ℕ} (hjk : j < k) {y : β}
    (hy : y ∈ nonDominatedFront A k) :
    ∃ x ∈ nonDominatedFront A j, x < y := by
  induction k generalizing y with
  | zero => exact absurd hjk (Nat.not_lt_zero j)
  | succ k ih =>
      obtain ⟨z, hz, hzy⟩ := exists_mem_prev_nonDominatedFront_lt hy
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
      · obtain ⟨x, hx, hxz⟩ := ih hlt hz
        exact ⟨x, hx, hxz.trans hzy⟩
      · exact ⟨z, hz, hzy⟩

end NonDominatedSorting

/-! ### Lebesgue dominated hypervolume indicator -/

section DominatedRegion

variable {ι : Type*}

/-- Axis-aligned box `Set.Icc y r` of objective vectors dominated by `y` and bounded above by the
reference point `r`. -/
@[expose] def dominatedBox (y r : ι → ℝ) : Set (ι → ℝ) :=
  Set.Icc y r

/-- Definitional equality for `PaperLib.Optimization.Multiobjective.dominatedBox`. -/
theorem dominatedBox_def (y r : ι → ℝ) : dominatedBox y r = Set.Icc y r :=
  rfl

/-- Membership characterization for `dominatedBox`. -/
@[simp, grind =]
theorem mem_dominatedBox_iff {y r z : ι → ℝ} :
    z ∈ dominatedBox y r ↔ y ≤ z ∧ z ≤ r :=
  Set.mem_Icc

/-- Intersection of two dominated boxes with common reference point `r` is the box of `y ⊔ z`. -/
theorem dominatedBox_inter_dominatedBox (y z r : ι → ℝ) :
    dominatedBox y r ∩ dominatedBox z r = dominatedBox (y ⊔ z) r := by
  ext x
  simp only [Set.mem_inter_iff, mem_dominatedBox_iff, sup_le_iff]
  tauto

/-- Region in `ι → ℝ` dominated by at least one point of `A` and bounded above by `r`. -/
@[expose] def dominatedRegion (A : Finset (ι → ℝ)) (r : ι → ℝ) : Set (ι → ℝ) :=
  ⋃ y ∈ A, Set.Icc y r

/-- Definitional equality for `PaperLib.Optimization.Multiobjective.dominatedRegion`. -/
theorem dominatedRegion_def (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    dominatedRegion A r = ⋃ y ∈ A, Set.Icc y r :=
  rfl

/-- Membership characterization for `dominatedRegion`. -/
@[grind =]
theorem mem_dominatedRegion_iff {A : Finset (ι → ℝ)} {r z : ι → ℝ} :
    z ∈ dominatedRegion A r ↔ ∃ y ∈ A, y ≤ z ∧ z ≤ r := by
  simp only [dominatedRegion_def, Set.mem_iUnion, Set.mem_Icc, exists_prop]

/-- The dominated region of the empty set is empty. -/
@[simp, grind =]
theorem dominatedRegion_empty (r : ι → ℝ) : dominatedRegion (∅ : Finset (ι → ℝ)) r = ∅ := by
  simp [dominatedRegion_def]

/-- The dominated region of a singleton `{y}` is `dominatedBox y r`. -/
@[simp, grind =]
theorem dominatedRegion_singleton (y r : ι → ℝ) :
    dominatedRegion {y} r = dominatedBox y r := by
  simp [dominatedRegion_def, dominatedBox_def]

/-- Each `dominatedBox y r` is closed in the product topology on `ι → ℝ`. -/
theorem isClosed_dominatedBox (y r : ι → ℝ) : IsClosed (dominatedBox y r) :=
  isClosed_Icc

/-- Each `dominatedBox y r` is compact in `ι → ℝ`. -/
theorem isCompact_dominatedBox (y r : ι → ℝ) : IsCompact (dominatedBox y r) := by
  rw [dominatedBox_def, ← Set.pi_univ_Icc]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `dominatedRegion A r` is closed as a finite union of closed boxes. -/
theorem isClosed_dominatedRegion (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    IsClosed (dominatedRegion A r) :=
  A.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_Icc

/-- `dominatedRegion A r` is compact as a finite union of compact boxes. -/
theorem isCompact_dominatedRegion (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    IsCompact (dominatedRegion A r) :=
  A.finite_toSet.isCompact_biUnion fun y _ ↦ isCompact_dominatedBox y r

/-- Restricting `A` to `paretoMinimalFinset A` leaves `dominatedRegion A r` unchanged. -/
theorem dominatedRegion_paretoMinimalFinset (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    dominatedRegion (paretoMinimalFinset A) r = dominatedRegion A r := by
  ext z
  simp only [mem_dominatedRegion_iff]
  refine ⟨fun ⟨y, hy, hyz, hzr⟩ ↦ ⟨y, paretoMinimalFinset_subset A hy, hyz, hzr⟩, ?_⟩
  rintro ⟨y, hy, hyz, hzr⟩
  obtain ⟨x, hx, hxy⟩ := exists_mem_paretoMinimalFinset_le hy
  exact ⟨x, hx, hxy.trans hyz, hzr⟩

/-- Set-dominance monotonicity of `dominatedRegion`: if every `b ∈ B` is dominated by some `a ∈ A`,
then `dominatedRegion B r ⊆ dominatedRegion A r`. -/
theorem dominatedRegion_subset_of_forall_exists_le {A B : Finset (ι → ℝ)} {r : ι → ℝ}
    (h : ∀ b ∈ B, ∃ a ∈ A, a ≤ b) :
    dominatedRegion B r ⊆ dominatedRegion A r := by
  intro z hz
  obtain ⟨b, hb, hbz, hzr⟩ := mem_dominatedRegion_iff.mp hz
  obtain ⟨a, ha, hab⟩ := h b hb
  exact mem_dominatedRegion_iff.mpr ⟨a, ha, hab.trans hbz, hzr⟩

/-- Subset monotonicity of `dominatedRegion` in `A`. -/
theorem dominatedRegion_mono_subset {A B : Finset (ι → ℝ)} {r : ι → ℝ} (h : A ⊆ B) :
    dominatedRegion A r ⊆ dominatedRegion B r :=
  dominatedRegion_subset_of_forall_exists_le fun a ha ↦ ⟨a, h ha, le_rfl⟩

/-- Monotonicity of `dominatedRegion` with respect to the reference point `r`. -/
theorem dominatedRegion_mono_ref {A : Finset (ι → ℝ)} {r₁ r₂ : ι → ℝ} (hr : r₁ ≤ r₂) :
    dominatedRegion A r₁ ⊆ dominatedRegion A r₂ := by
  intro z hz
  obtain ⟨y, hy, hyz, hzr₁⟩ := mem_dominatedRegion_iff.mp hz
  exact mem_dominatedRegion_iff.mpr ⟨y, hy, hyz, hzr₁.trans hr⟩

end DominatedRegion

section MeasurableDominatedRegion

variable {ι : Type*} [Countable ι]

/-- `dominatedBox y r` is measurable in `ι → ℝ`. -/
theorem measurableSet_dominatedBox (y r : ι → ℝ) : MeasurableSet (dominatedBox y r) := by
  rw [dominatedBox_def, ← Set.pi_univ_Icc]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- `dominatedRegion A r` is measurable in `ι → ℝ`. -/
theorem measurableSet_dominatedRegion (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    MeasurableSet (dominatedRegion A r) :=
  A.measurableSet_biUnion fun y _ ↦ measurableSet_dominatedBox y r

end MeasurableDominatedRegion

section Hypervolume

variable {ι : Type*} [Fintype ι]

/-- Product formula for the Lebesgue volume of `dominatedBox y r` in `ℝ≥0∞`. -/
theorem volume_dominatedBox_eq (y r : ι → ℝ) :
    MeasureTheory.volume (dominatedBox y r) = ∏ i : ι, ENNReal.ofReal (r i - y i) :=
  Real.volume_Icc_pi

/-- Every `dominatedBox y r` has finite Lebesgue volume `< ⊤`. -/
theorem volume_dominatedBox_lt_top (y r : ι → ℝ) :
    MeasureTheory.volume (dominatedBox y r) < ⊤ := by
  rw [volume_dominatedBox_eq]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

/-- Every `dominatedRegion A r` has finite Lebesgue volume `< ⊤`. -/
theorem volume_dominatedRegion_lt_top (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    MeasureTheory.volume (dominatedRegion A r) < ⊤ := by
  rw [dominatedRegion_def]
  exact (MeasureTheory.measure_biUnion_finset_le A fun y ↦ Set.Icc y r).trans_lt
    (ENNReal.sum_lt_top.mpr fun y _ ↦ volume_dominatedBox_lt_top y r)

/-- Lebesgue dominated hypervolume indicator of a finite objective set `A` relative to reference
point `r`. -/
@[expose] noncomputable def hypervolume (A : Finset (ι → ℝ)) (r : ι → ℝ) : ℝ :=
  (MeasureTheory.volume (dominatedRegion A r)).toReal

/-- Definitional equality for `PaperLib.Optimization.Multiobjective.hypervolume`. -/
theorem hypervolume_def (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    hypervolume A r = (MeasureTheory.volume (dominatedRegion A r)).toReal :=
  rfl

/-- The hypervolume indicator is always nonnegative. -/
theorem hypervolume_nonneg (A : Finset (ι → ℝ)) (r : ι → ℝ) : 0 ≤ hypervolume A r :=
  ENNReal.toReal_nonneg

/-- The hypervolume of the empty front is `0`. -/
@[simp, grind =]
theorem hypervolume_empty (r : ι → ℝ) : hypervolume (∅ : Finset (ι → ℝ)) r = 0 := by
  simp [hypervolume_def]

/-- Exact formula for the hypervolume of a singleton `{y}` relative to `r`. -/
theorem hypervolume_singleton (y r : ι → ℝ) :
    hypervolume {y} r = ∏ i : ι, max 0 (r i - y i) := by
  rw [hypervolume_def, dominatedRegion_singleton, volume_dominatedBox_eq,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases le_total 0 (r i - y i) with hle | hle
  · rw [ENNReal.toReal_ofReal hle, max_eq_right hle]
  · rw [ENNReal.ofReal_of_nonpos hle, ENNReal.toReal_zero, max_eq_left hle]

/-- When `y i ≤ r i` for every criterion `i`, `hypervolume {y} r = ∏ i, (r i - y i)`. -/
theorem hypervolume_singleton_of_le {y r : ι → ℝ} (h : ∀ i, y i ≤ r i) :
    hypervolume {y} r = ∏ i : ι, (r i - y i) := by
  rw [hypervolume_singleton]
  exact Finset.prod_congr rfl fun i _ ↦ max_eq_right (sub_nonneg.mpr (h i))

/-- Finite-subadditivity bound for `hypervolume` in terms of singleton hypervolumes. -/
theorem hypervolume_le_sum_singleton (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    hypervolume A r ≤ ∑ y ∈ A, hypervolume {y} r := by
  have hle : MeasureTheory.volume (dominatedRegion A r) ≤
      ∑ y ∈ A, MeasureTheory.volume (dominatedBox y r) := by
    rw [dominatedRegion_def]
    exact MeasureTheory.measure_biUnion_finset_le A fun y ↦ Set.Icc y r
  have htoReal := ENNReal.toReal_mono
    (ENNReal.sum_lt_top.mpr fun y _ ↦ volume_dominatedBox_lt_top y r).ne hle
  rw [← hypervolume_def,
    ENNReal.toReal_sum fun y _ ↦ (volume_dominatedBox_lt_top y r).ne] at htoReal
  refine htoReal.trans_eq (Finset.sum_congr rfl fun y _ ↦ ?_)
  rw [← dominatedRegion_singleton, ← hypervolume_def]

/-- Finite-subadditivity upper bound for `hypervolume` as a sum of box coordinate products. -/
theorem hypervolume_le_sum_prod_max (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    hypervolume A r ≤ ∑ y ∈ A, ∏ i : ι, max 0 (r i - y i) := by
  simpa only [hypervolume_singleton] using hypervolume_le_sum_singleton A r

/-- Strict positivity characterization for singleton hypervolume: `0 < hypervolume {y} r` if and
only if `y i < r i` for every criterion `i : ι`. -/
theorem hypervolume_singleton_pos_iff (y r : ι → ℝ) :
    0 < hypervolume {y} r ↔ ∀ i : ι, y i < r i := by
  rw [hypervolume_singleton]
  refine ⟨fun h i ↦ ?_,
    fun h ↦ Finset.prod_pos fun i _ ↦ lt_max_of_lt_right (sub_pos.mpr (h i))⟩
  by_contra hle
  have hzero : max 0 (r i - y i) = 0 := max_eq_left (sub_nonpos.mpr (not_lt.mp hle))
  have hprod : (∏ j : ι, max 0 (r j - y j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hzero
  linarith

/-- Pareto-front reduction invariance: restricting `A` to `paretoMinimalFinset A` preserves
`hypervolume`. -/
@[simp]
theorem hypervolume_paretoMinimalFinset (A : Finset (ι → ℝ)) (r : ι → ℝ) :
    hypervolume (paretoMinimalFinset A) r = hypervolume A r := by
  rw [hypervolume_def, dominatedRegion_paretoMinimalFinset, ← hypervolume_def]

/-- Set-dominance monotonicity of `hypervolume`: if every `b ∈ B` is dominated by some `a ∈ A`,
then `hypervolume B r ≤ hypervolume A r`. -/
theorem hypervolume_le_of_forall_exists_le {A B : Finset (ι → ℝ)} {r : ι → ℝ}
    (h : ∀ b ∈ B, ∃ a ∈ A, a ≤ b) :
    hypervolume B r ≤ hypervolume A r :=
  ENNReal.toReal_mono (volume_dominatedRegion_lt_top A r).ne
    (MeasureTheory.measure_mono (dominatedRegion_subset_of_forall_exists_le h))

/-- Subset monotonicity of `hypervolume`. -/
theorem hypervolume_mono_subset {A B : Finset (ι → ℝ)} {r : ι → ℝ} (h : A ⊆ B) :
    hypervolume A r ≤ hypervolume B r :=
  hypervolume_le_of_forall_exists_le fun a ha ↦ ⟨a, h ha, le_rfl⟩

/-- Reference-point monotonicity of `hypervolume`:
`r₁ ≤ r₂ → hypervolume A r₁ ≤ hypervolume A r₂`. -/
theorem hypervolume_mono_ref {A : Finset (ι → ℝ)} {r₁ r₂ : ι → ℝ} (hr : r₁ ≤ r₂) :
    hypervolume A r₁ ≤ hypervolume A r₂ :=
  ENNReal.toReal_mono (volume_dominatedRegion_lt_top A r₂).ne
    (MeasureTheory.measure_mono (dominatedRegion_mono_ref hr))

/-- Strict Pareto compliance of `hypervolume`: over `[Fintype ι] [Nonempty ι]`, if every `b ∈ B`
is dominated by some `a ∈ A` and some `aStar ∈ A` satisfies `∀ i, aStar i < r i` and is dominated
by no `b ∈ B`, then `hypervolume B r < hypervolume A r`. -/
theorem hypervolume_lt_of_forall_exists_le_and_strict [Nonempty ι]
    {A B : Finset (ι → ℝ)} {r aStar : ι → ℝ}
    (hdom : ∀ b ∈ B, ∃ a ∈ A, a ≤ b) (haStar : aStar ∈ A)
    (hr : ∀ i : ι, aStar i < r i) (hndom : ∀ b ∈ B, ¬ b ≤ aStar) :
    hypervolume B r < hypervolume A r := by
  have haStar_not_mem : aStar ∉ dominatedRegion B r := by
    rintro hmem
    obtain ⟨b, hb, hba, _⟩ := mem_dominatedRegion_iff.mp hmem
    exact hndom b hb hba
  obtain ⟨ε₁, hε₁, hball⟩ :=
    Metric.isOpen_iff.mp (isClosed_dominatedRegion B r).isOpen_compl aStar haStar_not_mem
  let ε₂ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ r i - aStar i
  have hε₂ : 0 < ε₂ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ sub_pos.mpr (hr i)
  let δ : ℝ := min (ε₁ / 2) ε₂
  have hδ : 0 < δ := lt_min (half_pos hε₁) hε₂
  let K : Set (ι → ℝ) := dominatedBox aStar fun i ↦ aStar i + δ
  have hKA : K ⊆ dominatedRegion A r := by
    intro z hz
    obtain ⟨hlo, hhi⟩ := mem_dominatedBox_iff.mp hz
    refine mem_dominatedRegion_iff.mpr ⟨aStar, haStar, hlo, fun i ↦ ?_⟩
    have hδ_le : δ ≤ r i - aStar i :=
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
    linarith [hhi i]
  have hdisj : Disjoint (dominatedRegion B r) K := by
    refine Set.disjoint_right.mpr fun z hzK hzB ↦ ?_
    obtain ⟨hlo, hhi⟩ := mem_dominatedBox_iff.mp hzK
    have hdist : z ∈ Metric.ball aStar ε₁ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε₁]
      intro i
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hlo i))]
      have hδ_lt : δ < ε₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₁)
      linarith [hhi i]
    exact hball hdist hzB
  have hvolK_pos : 0 < MeasureTheory.volume K := by
    rw [volume_dominatedBox_eq]
    have hprod : (∏ i : ι, ENNReal.ofReal (aStar i + δ - aStar i)) =
        (ENNReal.ofReal δ) ^ Fintype.card ι := by
      simp [add_sub_cancel_left]
    rw [hprod]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hδ).ne')
  have hvol_lt : MeasureTheory.volume (dominatedRegion B r) <
      MeasureTheory.volume (dominatedRegion A r) := by
    calc
      MeasureTheory.volume (dominatedRegion B r)
          < MeasureTheory.volume (dominatedRegion B r) + MeasureTheory.volume K :=
        ENNReal.lt_add_right (volume_dominatedRegion_lt_top B r).ne hvolK_pos.ne'
      _ = MeasureTheory.volume (dominatedRegion B r ∪ K) :=
        (MeasureTheory.measure_union hdisj (measurableSet_dominatedBox _ _)).symm
      _ ≤ MeasureTheory.volume (dominatedRegion A r) :=
        MeasureTheory.measure_mono
          (Set.union_subset (dominatedRegion_subset_of_forall_exists_le hdom) hKA)
  exact (ENNReal.toReal_lt_toReal (volume_dominatedRegion_lt_top B r).ne
    (volume_dominatedRegion_lt_top A r).ne).mpr hvol_lt

/-- Two-point inclusion-exclusion for `hypervolume` via `Set.Icc y r ∩ Set.Icc z r =
Set.Icc (y ⊔ z) r`. -/
theorem hypervolume_pair_eq_add_sub_sup [DecidableEq (ι → ℝ)] (y z r : ι → ℝ) :
    hypervolume {y, z} r = hypervolume {y} r + hypervolume {z} r - hypervolume {y ⊔ z} r := by
  have hunion : dominatedRegion ({y, z} : Finset (ι → ℝ)) r =
      dominatedBox y r ∪ dominatedBox z r := by
    ext x
    simp [dominatedRegion_def, dominatedBox_def]
  have hmeas := MeasureTheory.measure_union_add_inter (μ := MeasureTheory.volume)
    (dominatedBox y r) (measurableSet_dominatedBox z r)
  rw [← hunion, dominatedBox_inter_dominatedBox, ← dominatedRegion_singleton,
    ← dominatedRegion_singleton y, ← dominatedRegion_singleton z] at hmeas
  have htoReal := congrArg ENNReal.toReal hmeas
  rw [ENNReal.toReal_add (volume_dominatedRegion_lt_top _ r).ne
      (volume_dominatedRegion_lt_top _ r).ne,
    ENNReal.toReal_add (volume_dominatedRegion_lt_top _ r).ne
      (volume_dominatedRegion_lt_top _ r).ne] at htoReal
  simp only [← hypervolume_def] at htoReal
  linarith

end Hypervolume

/-! ### Planar `Fin 2 → ℝ` hypervolume formulas and benchmark witnesses -/

section PlanarHypervolume

/-- Planar singleton hypervolume formula on `Fin 2 → ℝ`. -/
theorem hypervolume_singleton_fin_two (y r : Fin 2 → ℝ) :
    hypervolume {y} r = max 0 (r 0 - y 0) * max 0 (r 1 - y 1) := by
  rw [hypervolume_singleton, Fin.prod_univ_two]

/-- Planar singleton hypervolume formula when `y ≤ r` coordinatewise. -/
theorem hypervolume_singleton_fin_two_of_le {y r : Fin 2 → ℝ} (h : ∀ i, y i ≤ r i) :
    hypervolume {y} r = (r 0 - y 0) * (r 1 - y 1) := by
  rw [hypervolume_singleton_of_le h, Fin.prod_univ_two]

/-- Explicit planar two-point hypervolume formula on `Fin 2 → ℝ`. -/
theorem hypervolume_pair_fin_two [DecidableEq (Fin 2 → ℝ)] (y z r : Fin 2 → ℝ) :
    hypervolume {y, z} r =
      max 0 (r 0 - y 0) * max 0 (r 1 - y 1) +
        max 0 (r 0 - z 0) * max 0 (r 1 - z 1) -
        max 0 (r 0 - max (y 0) (z 0)) * max 0 (r 1 - max (y 1) (z 1)) := by
  rw [hypervolume_pair_eq_add_sub_sup, hypervolume_singleton_fin_two,
    hypervolume_singleton_fin_two, hypervolume_singleton_fin_two]
  rfl

/-- Sweep-line slice formula for an ordered two-point planar front (`y 0 ≤ z 0 ≤ r 0` and
`z 1 ≤ y 1 ≤ r 1`). -/
theorem hypervolume_pair_fin_two_of_ordered [DecidableEq (Fin 2 → ℝ)] {y z r : Fin 2 → ℝ}
    (hyz0 : y 0 ≤ z 0) (hzr0 : z 0 ≤ r 0) (hzy1 : z 1 ≤ y 1) (hyr1 : y 1 ≤ r 1) :
    hypervolume {y, z} r = (z 0 - y 0) * (r 1 - y 1) + (r 0 - z 0) * (r 1 - z 1) := by
  rw [hypervolume_pair_fin_two, max_eq_right hyz0, max_eq_left hzy1,
    max_eq_right (sub_nonneg.mpr (hyz0.trans hzr0)), max_eq_right (sub_nonneg.mpr hyr1),
    max_eq_right (sub_nonneg.mpr hzr0), max_eq_right (sub_nonneg.mpr (hzy1.trans hyr1))]
  ring

/-- Benchmark two-point mutually non-dominated planar front `{(1, 4), (4, 1)}` in `Fin 2 → ℝ`. -/
@[expose] def planarFrontTwo : Finset (Fin 2 → ℝ) :=
  Finset.cons (![1, 4] : Fin 2 → ℝ) {![4, 1]} (by simp)

/-- Definitional equality for `PaperLib.Optimization.Multiobjective.planarFrontTwo`. -/
theorem planarFrontTwo_def :
    planarFrontTwo = Finset.cons (![1, 4] : Fin 2 → ℝ) {![4, 1]} (by simp) :=
  rfl

/-- Membership characterization for `planarFrontTwo`. -/
@[simp, grind =]
theorem mem_planarFrontTwo_iff {y : Fin 2 → ℝ} :
    y ∈ planarFrontTwo ↔ y = ![1, 4] ∨ y = ![4, 1] := by
  simp [planarFrontTwo_def]

/-- Augmented three-point planar front `{(2, 2), (1, 4), (4, 1)}` adding the Pareto-improving
point `(2, 2)` to `planarFrontTwo`. -/
@[expose] def planarFrontThree : Finset (Fin 2 → ℝ) :=
  Finset.cons (![2, 2] : Fin 2 → ℝ) planarFrontTwo (by simp)

/-- Definitional equality for `PaperLib.Optimization.Multiobjective.planarFrontThree`. -/
theorem planarFrontThree_def :
    planarFrontThree = Finset.cons (![2, 2] : Fin 2 → ℝ) planarFrontTwo (by simp) :=
  rfl

/-- Membership characterization for `planarFrontThree`. -/
@[simp, grind =]
theorem mem_planarFrontThree_iff {y : Fin 2 → ℝ} :
    y ∈ planarFrontThree ↔ y = ![2, 2] ∨ y = ![1, 4] ∨ y = ![4, 1] := by
  simp [planarFrontThree_def]

/-- Four-point planar population `{(3, 3), (2, 2), (1, 4), (4, 1)}` with two NSGA-II fronts. -/
@[expose] def planarPopulationFour : Finset (Fin 2 → ℝ) :=
  Finset.cons (![3, 3] : Fin 2 → ℝ) planarFrontThree (by simp)

/-- Definitional equality for `PaperLib.Optimization.Multiobjective.planarPopulationFour`. -/
theorem planarPopulationFour_def :
    planarPopulationFour = Finset.cons (![3, 3] : Fin 2 → ℝ) planarFrontThree (by simp) :=
  rfl

/-- Membership characterization for `planarPopulationFour`. -/
@[simp, grind =]
theorem mem_planarPopulationFour_iff {y : Fin 2 → ℝ} :
    y ∈ planarPopulationFour ↔ y = ![3, 3] ∨ y = ![2, 2] ∨ y = ![1, 4] ∨ y = ![4, 1] := by
  simp [planarPopulationFour_def]

/-- `planarFrontThree` is the rank-`0` NSGA-II non-dominated front of `planarPopulationFour`, and
`{(3, 3)}` is its rank-`1` front. -/
theorem nonDominatedFront_planarPopulationFour :
    nonDominatedFront planarPopulationFour 0 = planarFrontThree ∧
      nonDominatedFront planarPopulationFour 1 = {![3, 3]} := by
  have h0 : nonDominatedFront planarPopulationFour 0 = planarFrontThree := by
    ext y
    simp only [nonDominatedFront_zero, mem_paretoMinimalFinset_iff, mem_planarPopulationFour_iff,
      mem_planarFrontThree_iff]
    constructor
    · rintro ⟨rfl | hy, hmin⟩
      · exfalso
        refine hmin ![2, 2] (Or.inr (Or.inl rfl)) (Pi.lt_def.mpr ⟨fun i ↦ ?_, 0, by norm_num⟩)
        fin_cases i <;> norm_num
      · exact hy
    · rintro (rfl | rfl | rfl)
      · refine ⟨Or.inr (Or.inl rfl), ?_⟩
        rintro x (rfl | rfl | rfl | rfl) hlt
        · have h := (Pi.lt_def.mp hlt).1 0; norm_num at h
        · exact lt_irrefl _ hlt
        · have h := (Pi.lt_def.mp hlt).1 1; norm_num at h
        · have h := (Pi.lt_def.mp hlt).1 0; norm_num at h
      · refine ⟨Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        rintro x (rfl | rfl | rfl | rfl) hlt
        · have h := (Pi.lt_def.mp hlt).1 0; norm_num at h
        · have h := (Pi.lt_def.mp hlt).1 0; norm_num at h
        · exact lt_irrefl _ hlt
        · have h := (Pi.lt_def.mp hlt).1 0; norm_num at h
      · refine ⟨Or.inr (Or.inr (Or.inr rfl)), ?_⟩
        rintro x (rfl | rfl | rfl | rfl) hlt
        · have h := (Pi.lt_def.mp hlt).1 1; norm_num at h
        · have h := (Pi.lt_def.mp hlt).1 1; norm_num at h
        · have h := (Pi.lt_def.mp hlt).1 1; norm_num at h
        · exact lt_irrefl _ hlt
  refine ⟨h0, ?_⟩
  have hrem1 : remainingAfterFronts planarPopulationFour 1 = {![3, 3]} := by
    ext y
    simp only [mem_remainingAfterFronts_succ_iff, remainingAfterFronts_zero, h0,
      mem_planarPopulationFour_iff, mem_planarFrontThree_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hmem, hnot⟩ ↦ hmem.resolve_right hnot, ?_⟩
    rintro rfl
    exact ⟨Or.inl rfl, by simp⟩
  rw [nonDominatedFront_def, hrem1, paretoMinimalFinset_singleton]

/-- Exact hypervolume of `planarFrontTwo = {(1, 4), (4, 1)}` relative to `(5, 5)` equals `7`. -/
theorem hypervolume_planarFrontTwo : hypervolume planarFrontTwo ![5, 5] = 7 := by
  classical
  have heq : planarFrontTwo = ({![1, 4], ![4, 1]} : Finset (Fin 2 → ℝ)) := by
    ext y
    simp
  rw [heq, hypervolume_pair_fin_two_of_ordered (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- Positivity of `hypervolume planarFrontTwo ![5, 5]`. -/
theorem hypervolume_planarFrontTwo_pos : 0 < hypervolume planarFrontTwo ![5, 5] := by
  rw [hypervolume_planarFrontTwo]
  norm_num

/-- Adding the Pareto-improving point `(2, 2)` to `planarFrontTwo` strictly increases the
hypervolume indicator relative to `(5, 5)`. -/
theorem hypervolume_planarFrontTwo_lt_planarFrontThree :
    hypervolume planarFrontTwo ![5, 5] < hypervolume planarFrontThree ![5, 5] := by
  refine hypervolume_lt_of_forall_exists_le_and_strict (aStar := ![2, 2])
    (fun b hb ↦ ⟨b, Finset.mem_cons_of_mem hb, le_rfl⟩)
    (Finset.mem_cons_self _ _)
    (fun i ↦ by fin_cases i <;> norm_num) ?_
  intro b hb hle
  rcases mem_planarFrontTwo_iff.mp hb with rfl | rfl
  · have h1 := hle 1; norm_num at h1
  · have h0 := hle 0; norm_num at h0

/-- Exact hypervolume of the improved three-point planar front `planarFrontThree` relative to
`(5, 5)` equals `11`. -/
theorem hypervolume_planarFrontThree : hypervolume planarFrontThree ![5, 5] = 11 := by
  let S : Set (Fin 2 → ℝ) := Set.pi Set.univ fun i ↦ Set.Ico ((![2, 2] : Fin 2 → ℝ) i)
    ((![4, 4] : Fin 2 → ℝ) i)
  have hdecomp : dominatedRegion planarFrontThree ![5, 5] =
      dominatedRegion planarFrontTwo ![5, 5] ∪ S := by
    ext z
    simp only [mem_dominatedRegion_iff, mem_planarFrontThree_iff, mem_planarFrontTwo_iff,
      Set.mem_union, S, Set.mem_pi, Set.mem_univ, Set.mem_Ico, forall_const, Fin.forall_fin_two,
      Pi.le_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨y, rfl | rfl | rfl, ⟨hy0, hy1⟩, ⟨hz0, hz1⟩⟩
      · dsimp at hy0 hy1
        by_cases h40 : 4 ≤ z 0
        · exact Or.inl ⟨![4, 1], Or.inr rfl, ⟨h40, by norm_num; linarith⟩, ⟨hz0, hz1⟩⟩
        · by_cases h41 : 4 ≤ z 1
          · exact Or.inl ⟨![1, 4], Or.inl rfl, ⟨by norm_num; linarith, h41⟩, ⟨hz0, hz1⟩⟩
          · exact Or.inr ⟨⟨hy0, lt_of_not_ge h40⟩, ⟨hy1, lt_of_not_ge h41⟩⟩
      · exact Or.inl ⟨![1, 4], Or.inl rfl, ⟨hy0, hy1⟩, ⟨hz0, hz1⟩⟩
      · exact Or.inl ⟨![4, 1], Or.inr rfl, ⟨hy0, hy1⟩, ⟨hz0, hz1⟩⟩
    · rintro (⟨y, rfl | rfl, hyz, hzr⟩ | ⟨⟨h20, h40⟩, ⟨h21, h41⟩⟩)
      · exact ⟨![1, 4], Or.inr (Or.inl rfl), hyz, hzr⟩
      · exact ⟨![4, 1], Or.inr (Or.inr rfl), hyz, hzr⟩
      · exact ⟨![2, 2], Or.inl rfl, ⟨h20, h21⟩, ⟨by linarith, by linarith⟩⟩
  have hdisj : Disjoint (dominatedRegion planarFrontTwo ![5, 5]) S := by
    refine Set.disjoint_right.mpr fun z hzS hz2 ↦ ?_
    simp only [S, Set.mem_pi, Set.mem_univ, Set.mem_Ico, forall_const, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hzS
    obtain ⟨y, hy, hyz, _⟩ := mem_dominatedRegion_iff.mp hz2
    rcases mem_planarFrontTwo_iff.mp hy with rfl | rfl
    · have h := hyz 1; norm_num at h; linarith [hzS.2.2]
    · have h := hyz 0; norm_num at h; linarith [hzS.1.2]
  have hmeasS : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hvolS : MeasureTheory.volume S < ⊤ := by
    rw [Real.volume_pi_Ico]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  have htoRealS : (MeasureTheory.volume S).toReal = 4 := by
    have hle : (![2, 2] : Fin 2 → ℝ) ≤ ![4, 4] := fun i ↦ by fin_cases i <;> norm_num
    rw [Real.volume_pi_Ico_toReal hle, Fin.prod_univ_two]
    norm_num
  rw [hypervolume_def, hdecomp, MeasureTheory.measure_union hdisj hmeasS,
    ENNReal.toReal_add (volume_dominatedRegion_lt_top _ _).ne hvolS.ne, ← hypervolume_def,
    hypervolume_planarFrontTwo, htoRealS]
  norm_num

/-- Coordinatewise join `(1, 4) ⊔ (3, 2) = (3, 4)` in `Fin 2 → ℝ`. -/
theorem sup_planar_benchmark_fin_two :
    (![1, 4] : Fin 2 → ℝ) ⊔ ![3, 2] = ![3, 4] := by
  ext i
  fin_cases i
  · change max (1 : ℝ) 3 = 3; norm_num
  · change max (4 : ℝ) 2 = 4; norm_num

/-- Exact hypervolume of `{(1, 4), (3, 2)}` relative to `(5, 5)` equals `8`. -/
theorem hypervolume_planar_pair_fin_two [DecidableEq (Fin 2 → ℝ)] :
    hypervolume ({![1, 4], ![3, 2]} : Finset (Fin 2 → ℝ)) ![5, 5] = 8 := by
  rw [hypervolume_pair_fin_two_of_ordered (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- On `{(1, 4), (3, 2), (4, 4)}`, the rank-`0` non-dominated front is `{(1, 4), (3, 2)}`. -/
theorem nonDominatedFront_planar_triple_zero [DecidableEq (Fin 2 → ℝ)] :
    nonDominatedFront ({![1, 4], ![3, 2], ![4, 4]} : Finset (Fin 2 → ℝ)) 0 =
      {![1, 4], ![3, 2]} := by
  ext y
  simp only [nonDominatedFront_zero, mem_paretoMinimalFinset_iff, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, hmin⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      refine hmin ![3, 2] (Or.inr (Or.inl rfl)) (Pi.lt_def.mpr ⟨fun i ↦ ?_, 0, by norm_num⟩)
      fin_cases i <;> norm_num
  · rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, ?_⟩
      rintro x (rfl | rfl | rfl) hlt
      · exact lt_irrefl _ hlt
      · have h := (Pi.lt_def.mp hlt).1 0; norm_num at h
      · have h := (Pi.lt_def.mp hlt).1 0; norm_num at h
    · refine ⟨Or.inr (Or.inl rfl), ?_⟩
      rintro x (rfl | rfl | rfl) hlt
      · have h := (Pi.lt_def.mp hlt).1 1; norm_num at h
      · exact lt_irrefl _ hlt
      · have h := (Pi.lt_def.mp hlt).1 0; norm_num at h

/-- On `{(1, 4), (3, 2), (4, 4)}`, the rank-`1` non-dominated front is `{(4, 4)}`. -/
theorem nonDominatedFront_planar_triple_one [DecidableEq (Fin 2 → ℝ)] :
    nonDominatedFront ({![1, 4], ![3, 2], ![4, 4]} : Finset (Fin 2 → ℝ)) 1 = {![4, 4]} := by
  have hrem1 : remainingAfterFronts
      ({![1, 4], ![3, 2], ![4, 4]} : Finset (Fin 2 → ℝ)) 1 = {![4, 4]} := by
    ext y
    simp only [mem_remainingAfterFronts_succ_iff, remainingAfterFronts_zero,
      nonDominatedFront_planar_triple_zero, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hmem, hnot⟩ ↦ ?_, ?_⟩
    · rcases hmem with rfl | rfl | rfl
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      · rfl
    · rintro rfl
      refine ⟨Or.inr (Or.inr rfl), ?_⟩
      rintro (heq | heq)
      · have h := congrFun heq 0; norm_num at h
      · have h := congrFun heq 0; norm_num at h
  rw [nonDominatedFront_def, hrem1, paretoMinimalFinset_singleton]

/-- Adjoining the dominated point `(4, 4)` to `{(1, 4), (3, 2)}` preserves the hypervolume `8`
relative to `(5, 5)`. -/
theorem hypervolume_planar_triple_fin_two [DecidableEq (Fin 2 → ℝ)] :
    hypervolume ({![1, 4], ![3, 2], ![4, 4]} : Finset (Fin 2 → ℝ)) ![5, 5] = 8 := by
  rw [← hypervolume_paretoMinimalFinset, ← nonDominatedFront_zero,
    nonDominatedFront_planar_triple_zero, hypervolume_planar_pair_fin_two]

/-- On the convex-hull-supported subset `{(1, 5), (5, 1)}` relative to `(6, 6)`, hypervolume
equals `9`. -/
theorem hypervolume_nonconvex_pair_fin_two [DecidableEq (Fin 2 → ℝ)] :
    hypervolume ({![1, 5], ![5, 1]} : Finset (Fin 2 → ℝ)) ![6, 6] = 9 := by
  rw [hypervolume_pair_fin_two_of_ordered (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- On the non-convex Pareto front `{(1, 5), (5, 1), (4, 4)}` relative to `(6, 6)`, hypervolume
equals `10`. -/
theorem hypervolume_nonconvex_triple_fin_two [DecidableEq (Fin 2 → ℝ)] :
    hypervolume ({![1, 5], ![5, 1], ![4, 4]} : Finset (Fin 2 → ℝ)) ![6, 6] = 10 := by
  let B : Finset (Fin 2 → ℝ) := {![1, 5], ![5, 1]}
  let C : Finset (Fin 2 → ℝ) := {![4, 5], ![5, 4]}
  have hunion : dominatedRegion ({![1, 5], ![5, 1], ![4, 4]} : Finset (Fin 2 → ℝ)) ![6, 6] =
      dominatedRegion B ![6, 6] ∪ dominatedBox ![4, 4] ![6, 6] := by
    ext z
    simp only [mem_dominatedRegion_iff, mem_dominatedBox_iff, Set.mem_union, Finset.mem_insert,
      Finset.mem_singleton, B]
    constructor
    · rintro ⟨y, rfl | rfl | rfl, hyz, hzr⟩
      · exact Or.inl ⟨![1, 5], Or.inl rfl, hyz, hzr⟩
      · exact Or.inl ⟨![5, 1], Or.inr rfl, hyz, hzr⟩
      · exact Or.inr ⟨hyz, hzr⟩
    · rintro (⟨y, rfl | rfl, hyz, hzr⟩ | ⟨hyz, hzr⟩)
      · exact ⟨![1, 5], Or.inl rfl, hyz, hzr⟩
      · exact ⟨![5, 1], Or.inr (Or.inl rfl), hyz, hzr⟩
      · exact ⟨![4, 4], Or.inr (Or.inr rfl), hyz, hzr⟩
  have hinter : dominatedRegion B ![6, 6] ∩ dominatedBox ![4, 4] ![6, 6] =
      dominatedRegion C ![6, 6] := by
    ext z
    simp only [Set.mem_inter_iff, mem_dominatedRegion_iff, mem_dominatedBox_iff, Finset.mem_insert,
      Finset.mem_singleton, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, B, C]
    constructor
    · rintro ⟨⟨y, rfl | rfl, ⟨hy0, hy1⟩, ⟨hz0, hz1⟩⟩, ⟨h40, h41⟩, _⟩
      · exact ⟨![4, 5], Or.inl rfl, ⟨h40, hy1⟩, ⟨hz0, hz1⟩⟩
      · exact ⟨![5, 4], Or.inr rfl, ⟨hy0, h41⟩, ⟨hz0, hz1⟩⟩
    · rintro ⟨y, rfl | rfl, ⟨hy0, hy1⟩, ⟨hz0, hz1⟩⟩
      · dsimp at hy0 hy1
        exact ⟨⟨![1, 5], Or.inl rfl, ⟨by dsimp; linarith, hy1⟩, ⟨hz0, hz1⟩⟩,
          ⟨hy0, by linarith⟩, ⟨hz0, hz1⟩⟩
      · dsimp at hy0 hy1
        exact ⟨⟨![5, 1], Or.inr rfl, ⟨hy0, by dsimp; linarith⟩, ⟨hz0, hz1⟩⟩,
          ⟨by linarith, hy1⟩, ⟨hz0, hz1⟩⟩
  have hmeas := MeasureTheory.measure_union_add_inter (μ := MeasureTheory.volume)
    (dominatedRegion B ![6, 6]) (measurableSet_dominatedBox ![4, 4] ![6, 6])
  rw [← hunion, hinter, ← dominatedRegion_singleton ![4, 4] ![6, 6]] at hmeas
  have htoReal := congrArg ENNReal.toReal hmeas
  rw [ENNReal.toReal_add (volume_dominatedRegion_lt_top _ _).ne
      (volume_dominatedRegion_lt_top _ _).ne,
    ENNReal.toReal_add (volume_dominatedRegion_lt_top _ _).ne
      (volume_dominatedRegion_lt_top _ _).ne] at htoReal
  simp only [← hypervolume_def] at htoReal
  have hB : hypervolume B ![6, 6] = 9 := hypervolume_nonconvex_pair_fin_two
  have hw : hypervolume ({![4, 4]} : Finset (Fin 2 → ℝ)) ![6, 6] = 4 := by
    rw [hypervolume_singleton_fin_two_of_le (fun i ↦ by fin_cases i <;> norm_num)]
    norm_num
  have hC : hypervolume C ![6, 6] = 3 := by
    rw [hypervolume_pair_fin_two_of_ordered (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  linarith

/-- Strict Pareto compliance on a non-convex front: adding the unsupported Pareto point
`(4, 4)` to `{(1, 5), (5, 1)}` strictly increases hypervolume relative to `(6, 6)`. -/
theorem hypervolume_nonconvex_pair_lt_triple_fin_two [DecidableEq (Fin 2 → ℝ)] :
    hypervolume ({![1, 5], ![5, 1]} : Finset (Fin 2 → ℝ)) ![6, 6] <
      hypervolume ({![1, 5], ![5, 1], ![4, 4]} : Finset (Fin 2 → ℝ)) ![6, 6] := by
  rw [hypervolume_nonconvex_pair_fin_two, hypervolume_nonconvex_triple_fin_two]
  norm_num

end PlanarHypervolume

end PaperLib.Optimization.Multiobjective
