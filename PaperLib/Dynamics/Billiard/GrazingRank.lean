module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Grazing-Rank Classification and Disjoint Fiber Partitions of Homogeneity Components

This module formalizes the $n$-step regularity predicate `Dynamics.IsRegularAtStep`, the nearly
grazing predicate `Dynamics.IsNearlyGrazingAtStep`, the grazing-step set `Dynamics.grazingStepSet`,
the minimal grazing rank `Dynamics.grazingRank`, and the induced partition of any finite family of
homogeneity components into `Dynamics.regularComponentSet` and rank-$r$ grazing fibers
`Dynamics.grazingRankFiber` ($1 \le r \le n$), together with additive finite-sum decompositions.

## Main declarations

- `Dynamics.IsRegularAtStep`, `Dynamics.IsNearlyGrazingAtStep`,
  `Dynamics.isNearlyGrazingAtStep_iff_not_isRegularAtStep`, `Dynamics.grazingStepSet`,
  `Dynamics.grazingRank`: $n$-step regularity and nearly grazing predicates, backward grazing-step
  sets $\mathcal{P}_n(\chi, i) = \{p \in \{1, \dots, n\} \mid \chi(i, n - p) = 0\}$, and
  minimal grazing rank $\mathrm{rk}_n(\chi, i)$.
- `Dynamics.grazingRank_le`, `Dynamics.grazingRank_eq_zero_iff`,
  `Dynamics.one_le_grazingRank_iff`, `Dynamics.apply_sub_grazingRank_eq_zero`,
  `Dynamics.apply_sub_eq_one_of_lt_grazingRank`, `Dynamics.grazingRank_eq_iff_of_one_le`: range and
  minimality characterizations of `Dynamics.grazingRank`.
- `Dynamics.regularComponentSet`, `Dynamics.grazingRankFiber`,
  `Dynamics.disjoint_regularComponentSet_grazingRankFiber`,
  `Dynamics.pairwiseDisjoint_grazingRankFiber`,
  `Dynamics.regularComponentSet_union_biUnion_grazingRankFiber`,
  `Dynamics.sum_eq_sum_regularComponentSet_add_sum_grazingRankFiber`: disjoint fiber partition and
  exact finite-sum decomposition across regular components and rank-$r$ grazing fibers.
- `Dynamics.exists_nontrivial_isRegularAtStep`,
  `Dynamics.exists_nontrivial_not_isRegularAtStep`,
  `Dynamics.exists_nontrivial_isNearlyGrazingAtStep`,
  `Dynamics.exists_nontrivial_not_isNearlyGrazingAtStep`,
  `Dynamics.exists_nontrivial_grazingRank_partition`: concrete examples on nontrivial carriers.
-/

public section

namespace Dynamics

section GrazingRankCore

variable {ι : Type*}

private lemma fin_two_eq_zero_iff_ne_one (x : Fin 2) : x = 0 ↔ x ≠ 1 := by
  omega

private lemma fin_two_eq_one_iff_ne_zero (x : Fin 2) : x = 1 ↔ x ≠ 0 := by
  omega

/-- Component $i \in \iota$ is **regular at step $n$** under main-strip indicator
$\chi : \iota \to \mathbb{N} \to \mathrm{Fin}\,2$ if $\chi(i, l) = 1$ for all $0 \le l < n$. -/
@[expose] def IsRegularAtStep (n : ℕ) (χ : ι → ℕ → Fin 2) (i : ι) : Prop :=
  ∀ l < n, χ i l = 1

/-- Definitional expansion of `Dynamics.IsRegularAtStep`. -/
lemma isRegularAtStep_def (n : ℕ) (χ : ι → ℕ → Fin 2) (i : ι) :
    IsRegularAtStep n χ i = (∀ l < n, χ i l = 1) :=
  rfl

/-- Characterization of `Dynamics.IsRegularAtStep`. -/
lemma isRegularAtStep_iff {n : ℕ} {χ : ι → ℕ → Fin 2} {i : ι} :
    IsRegularAtStep n χ i ↔ ∀ l < n, χ i l = 1 :=
  Iff.rfl

/-- Every component is vacuously regular at step $0$. -/
lemma isRegularAtStep_zero (χ : ι → ℕ → Fin 2) (i : ι) :
    IsRegularAtStep 0 χ i :=
  fun _ hl ↦ absurd hl (Nat.not_lt_zero _)

/-- Antitonicity of `Dynamics.IsRegularAtStep` in the horizon $n$. -/
lemma IsRegularAtStep.anti {m n : ℕ} {χ : ι → ℕ → Fin 2} {i : ι} (hmn : m ≤ n)
    (h : IsRegularAtStep n χ i) :
    IsRegularAtStep m χ i :=
  fun l hl ↦ h l (lt_of_lt_of_le hl hmn)

/-- Component $i \in \iota$ is **nearly grazing at step $n$** under main-strip indicator
$\chi : \iota \to \mathbb{N} \to \mathrm{Fin}\,2$ if $\chi(i, l) = 0$ for some $0 \le l < n$. -/
@[expose] def IsNearlyGrazingAtStep (n : ℕ) (χ : ι → ℕ → Fin 2) (i : ι) : Prop :=
  ∃ l < n, χ i l = 0

/-- Definitional expansion of `Dynamics.IsNearlyGrazingAtStep`. -/
lemma isNearlyGrazingAtStep_def (n : ℕ) (χ : ι → ℕ → Fin 2) (i : ι) :
    IsNearlyGrazingAtStep n χ i = (∃ l < n, χ i l = 0) :=
  rfl

/-- Characterization of `Dynamics.IsNearlyGrazingAtStep`. -/
lemma isNearlyGrazingAtStep_iff {n : ℕ} {χ : ι → ℕ → Fin 2} {i : ι} :
    IsNearlyGrazingAtStep n χ i ↔ ∃ l < n, χ i l = 0 :=
  Iff.rfl

/-- Exact complementarity between `Dynamics.IsNearlyGrazingAtStep` and `Dynamics.IsRegularAtStep`
for $\{0, 1\}$-valued main-strip indicators $\chi : \iota \to \mathbb{N} \to \mathrm{Fin}\,2$. -/
theorem isNearlyGrazingAtStep_iff_not_isRegularAtStep {n : ℕ} {χ : ι → ℕ → Fin 2} {i : ι} :
    IsNearlyGrazingAtStep n χ i ↔ ¬ IsRegularAtStep n χ i := by
  rw [isNearlyGrazingAtStep_iff, isRegularAtStep_iff]
  push Not
  exact exists_congr fun l ↦ and_congr_right fun _ ↦ fin_two_eq_zero_iff_ne_one (χ i l)

/-- Negating `Dynamics.IsNearlyGrazingAtStep` recovers `Dynamics.IsRegularAtStep`. -/
theorem not_isNearlyGrazingAtStep_iff_isRegularAtStep {n : ℕ} {χ : ι → ℕ → Fin 2} {i : ι} :
    ¬ IsNearlyGrazingAtStep n χ i ↔ IsRegularAtStep n χ i := by
  rw [isNearlyGrazingAtStep_iff_not_isRegularAtStep, not_not]

/-- Monotonicity of `Dynamics.IsNearlyGrazingAtStep` in the horizon $n$. -/
lemma IsNearlyGrazingAtStep.mono {m n : ℕ} {χ : ι → ℕ → Fin 2} {i : ι} (hmn : m ≤ n)
    (h : IsNearlyGrazingAtStep m χ i) :
    IsNearlyGrazingAtStep n χ i := by
  obtain ⟨l, hl, h0⟩ := h
  exact ⟨l, lt_of_lt_of_le hl hmn, h0⟩

/-- The finite set $\mathcal{P}_n(\chi, i) = \{p \in \{1, \dots, n\} \mid \chi(i, n - p) = 0\}$
of backward step offsets at which component $i$ lies outside the main strip. -/
@[expose] def grazingStepSet (n : ℕ) (χ : ι → ℕ → Fin 2) (i : ι) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun p ↦ χ i (n - p) = 0

/-- Definitional expansion of `Dynamics.grazingStepSet`. -/
lemma grazingStepSet_def (n : ℕ) (χ : ι → ℕ → Fin 2) (i : ι) :
    grazingStepSet n χ i = (Finset.Icc 1 n).filter fun p ↦ χ i (n - p) = 0 :=
  rfl

/-- Membership characterization for `Dynamics.grazingStepSet`. -/
@[simp, grind =]
lemma mem_grazingStepSet_iff {n : ℕ} {χ : ι → ℕ → Fin 2} {i : ι} {p : ℕ} :
    p ∈ grazingStepSet n χ i ↔ (1 ≤ p ∧ p ≤ n) ∧ χ i (n - p) = 0 := by
  simp [grazingStepSet_def]

/-- At step $n = 0$, `Dynamics.grazingStepSet` is empty. -/
@[simp, grind =]
lemma grazingStepSet_zero (χ : ι → ℕ → Fin 2) (i : ι) :
    grazingStepSet 0 χ i = ∅ := by
  ext p
  simp only [mem_grazingStepSet_iff, Finset.notMem_empty, iff_false]
  omega

/-- `Dynamics.grazingStepSet` is nonempty if and only if component $i$ is nearly grazing at step
$n$. -/
theorem grazingStepSet_nonempty_iff {n : ℕ} {χ : ι → ℕ → Fin 2} {i : ι} :
    (grazingStepSet n χ i).Nonempty ↔ IsNearlyGrazingAtStep n χ i := by
  constructor
  · rintro ⟨p, hp⟩
    rw [mem_grazingStepSet_iff] at hp
    exact ⟨n - p, by omega, hp.2⟩
  · rintro ⟨l, hln, hl0⟩
    refine ⟨n - l, ?_⟩
    rw [mem_grazingStepSet_iff]
    refine ⟨⟨by omega, Nat.sub_le n l⟩, ?_⟩
    have hsub : n - (n - l) = l := by omega
    rw [hsub]
    exact hl0

/-- `Dynamics.grazingStepSet` is empty if and only if component $i$ is regular at step $n$. -/
theorem grazingStepSet_eq_empty_iff {n : ℕ} {χ : ι → ℕ → Fin 2} {i : ι} :
    grazingStepSet n χ i = ∅ ↔ IsRegularAtStep n χ i := by
  rw [← Finset.not_nonempty_iff_eq_empty, grazingStepSet_nonempty_iff,
    not_isNearlyGrazingAtStep_iff_isRegularAtStep]

/-- The **grazing rank** $\mathrm{rk}_n(\chi, i)$ of component $i$ at step $n$, equal to
$\min \mathcal{P}_n(\chi, i)$ when $\mathcal{P}_n(\chi, i) \ne \emptyset$ and $0$ otherwise. -/
@[expose] def grazingRank (n : ℕ) (χ : ι → ℕ → Fin 2) (i : ι) : ℕ :=
  if h : (grazingStepSet n χ i).Nonempty then (grazingStepSet n χ i).min' h else 0

/-- Definitional expansion of `Dynamics.grazingRank`. -/
lemma grazingRank_def (n : ℕ) (χ : ι → ℕ → Fin 2) (i : ι) :
    grazingRank n χ i =
      if h : (grazingStepSet n χ i).Nonempty then (grazingStepSet n χ i).min' h else 0 :=
  rfl

/-- When `Dynamics.grazingStepSet` is nonempty, `Dynamics.grazingRank` equals its minimum. -/
lemma grazingRank_eq_min' {n : ℕ} {χ : ι → ℕ → Fin 2} {i : ι}
    (h : (grazingStepSet n χ i).Nonempty) :
    grazingRank n χ i = (grazingStepSet n χ i).min' h := by
  simp [grazingRank_def, h]

/-- At step $n = 0$, every component has grazing rank $0$. -/
@[simp, grind =]
lemma grazingRank_zero (χ : ι → ℕ → Fin 2) (i : ι) :
    grazingRank 0 χ i = 0 := by
  simp [grazingRank_def]

/-- Every component has grazing rank at most $n$: $0 \le \mathrm{rk}_n(\chi, i) \le n$. -/
theorem grazingRank_le (n : ℕ) (χ : ι → ℕ → Fin 2) (i : ι) :
    grazingRank n χ i ≤ n := by
  rw [grazingRank_def]
  split_ifs with h
  · have hmem := Finset.min'_mem (grazingStepSet n χ i) h
    rw [mem_grazingStepSet_iff] at hmem
    exact hmem.1.2
  · exact Nat.zero_le n

/-- A component has grazing rank $0$ at step $n$ if and only if it is regular at step $n$. -/
theorem grazingRank_eq_zero_iff {n : ℕ} {χ : ι → ℕ → Fin 2} {i : ι} :
    grazingRank n χ i = 0 ↔ IsRegularAtStep n χ i := by
  rw [grazingRank_def]
  split_ifs with h
  · have hmem := Finset.min'_mem (grazingStepSet n χ i) h
    rw [mem_grazingStepSet_iff] at hmem
    have hpos : 1 ≤ (grazingStepSet n χ i).min' h := hmem.1.1
    have hnot : ¬ IsRegularAtStep n χ i := by
      rw [← not_isNearlyGrazingAtStep_iff_isRegularAtStep, not_not, ← grazingStepSet_nonempty_iff]
      exact h
    exact ⟨fun h0 ↦ absurd h0 (by omega), fun hreg ↦ absurd hreg hnot⟩
  · simp only [true_iff]
    rwa [← not_isNearlyGrazingAtStep_iff_isRegularAtStep, ← grazingStepSet_nonempty_iff]

/-- A component has grazing rank $\ge 1$ at step $n$ if and only if it is nearly grazing at step
$n$. -/
theorem one_le_grazingRank_iff {n : ℕ} {χ : ι → ℕ → Fin 2} {i : ι} :
    1 ≤ grazingRank n χ i ↔ IsNearlyGrazingAtStep n χ i := by
  have h0 : 1 ≤ grazingRank n χ i ↔ grazingRank n χ i ≠ 0 := by omega
  rw [h0, ne_eq, grazingRank_eq_zero_iff, isNearlyGrazingAtStep_iff_not_isRegularAtStep]

/-- Positivity of `Dynamics.grazingRank` characterizes `Dynamics.IsNearlyGrazingAtStep`. -/
lemma grazingRank_pos_iff {n : ℕ} {χ : ι → ℕ → Fin 2} {i : ι} :
    0 < grazingRank n χ i ↔ IsNearlyGrazingAtStep n χ i := by
  rw [Nat.pos_iff_ne_zero, ne_eq, grazingRank_eq_zero_iff,
    isNearlyGrazingAtStep_iff_not_isRegularAtStep]

/-- Whenever $\mathrm{rk}_n(\chi, i) \ge 1$, the grazing rank belongs to
`Dynamics.grazingStepSet`. -/
lemma grazingRank_mem_grazingStepSet {n : ℕ} {χ : ι → ℕ → Fin 2} {i : ι}
    (h : 1 ≤ grazingRank n χ i) :
    grazingRank n χ i ∈ grazingStepSet n χ i := by
  have hne : (grazingStepSet n χ i).Nonempty :=
    grazingStepSet_nonempty_iff.mpr (one_le_grazingRank_iff.mp h)
  rw [grazingRank_eq_min' hne]
  exact Finset.min'_mem _ hne

/-- When $r = \mathrm{rk}_n(\chi, i) \ge 1$, component $i$ is outside the main strip at step
$n - r$: $\chi(i, n - r) = 0$. -/
theorem apply_sub_grazingRank_eq_zero {n : ℕ} {χ : ι → ℕ → Fin 2} {i : ι}
    (h : 1 ≤ grazingRank n χ i) :
    χ i (n - grazingRank n χ i) = 0 :=
  (mem_grazingStepSet_iff.mp (grazingRank_mem_grazingStepSet h)).2

/-- Minimality of `Dynamics.grazingRank`: for every $1 \le p < \mathrm{rk}_n(\chi, i)$, component
$i$ lies in the main strip at step $n - p$, i.e. $\chi(i, n - p) = 1$. -/
theorem apply_sub_eq_one_of_lt_grazingRank {n p : ℕ} {χ : ι → ℕ → Fin 2} {i : ι}
    (hp1 : 1 ≤ p) (hpr : p < grazingRank n χ i) :
    χ i (n - p) = 1 := by
  have hr1 : 1 ≤ grazingRank n χ i := by omega
  have hne : (grazingStepSet n χ i).Nonempty :=
    grazingStepSet_nonempty_iff.mpr (one_le_grazingRank_iff.mp hr1)
  have hp_le_n : p ≤ n := le_trans (le_of_lt hpr) (grazingRank_le n χ i)
  have hnot_mem : p ∉ grazingStepSet n χ i := fun hp_mem ↦ by
    have hmin : grazingRank n χ i ≤ p := by
      rw [grazingRank_eq_min' hne]
      exact Finset.min'_le _ p hp_mem
    omega
  rw [mem_grazingStepSet_iff, not_and] at hnot_mem
  exact (fin_two_eq_one_iff_ne_zero _).mpr (hnot_mem ⟨hp1, hp_le_n⟩)

/-- Exact characterization of positive grazing rank $r \ge 1$: $\mathrm{rk}_n(\chi, i) = r$ if and
only if $r \le n$, $\chi(i, n - r) = 0$, and $\chi(i, n - p) = 1$ for all $1 \le p < r$. -/
theorem grazingRank_eq_iff_of_one_le {n r : ℕ} {χ : ι → ℕ → Fin 2} {i : ι} (hr : 1 ≤ r) :
    grazingRank n χ i = r ↔
      r ≤ n ∧ χ i (n - r) = 0 ∧ ∀ p, 1 ≤ p → p < r → χ i (n - p) = 1 := by
  constructor
  · rintro rfl
    exact ⟨grazingRank_le n χ i, apply_sub_grazingRank_eq_zero hr,
      fun p hp1 hpr ↦ apply_sub_eq_one_of_lt_grazingRank hp1 hpr⟩
  · rintro ⟨hrn, hr0, hmin⟩
    have hr_mem : r ∈ grazingStepSet n χ i := mem_grazingStepSet_iff.mpr ⟨⟨hr, hrn⟩, hr0⟩
    have hne : (grazingStepSet n χ i).Nonempty := ⟨r, hr_mem⟩
    rw [grazingRank_eq_min' hne]
    refine le_antisymm (Finset.min'_le _ r hr_mem) (Finset.le_min' _ _ _ fun p hp ↦ ?_)
    rw [mem_grazingStepSet_iff] at hp
    by_contra hlt
    have h1 : χ i (n - p) = 1 := hmin p hp.1.1 (Nat.lt_of_not_ge hlt)
    omega

end GrazingRankCore

section FiberPartition

variable {ι : Type*}

/-- The subset $I^{\mathrm{reg}}_n(\chi) = \{i \in I \mid \mathrm{rk}_n(\chi, i) = 0\}$ of
components in $I$ that are regular at step $n$. -/
@[expose] def regularComponentSet (I : Finset ι) (n : ℕ) (χ : ι → ℕ → Fin 2) : Finset ι :=
  I.filter fun i ↦ grazingRank n χ i = 0

/-- Definitional expansion of `Dynamics.regularComponentSet`. -/
lemma regularComponentSet_def (I : Finset ι) (n : ℕ) (χ : ι → ℕ → Fin 2) :
    regularComponentSet I n χ = I.filter fun i ↦ grazingRank n χ i = 0 :=
  rfl

/-- Membership characterization for `Dynamics.regularComponentSet`. -/
@[simp, grind =]
lemma mem_regularComponentSet_iff {I : Finset ι} {n : ℕ} {χ : ι → ℕ → Fin 2} {i : ι} :
    i ∈ regularComponentSet I n χ ↔ i ∈ I ∧ grazingRank n χ i = 0 :=
  Finset.mem_filter

/-- Membership in `Dynamics.regularComponentSet` characterized via `Dynamics.IsRegularAtStep`. -/
lemma mem_regularComponentSet_iff_isRegularAtStep {I : Finset ι} {n : ℕ} {χ : ι → ℕ → Fin 2}
    {i : ι} :
    i ∈ regularComponentSet I n χ ↔ i ∈ I ∧ IsRegularAtStep n χ i := by
  rw [mem_regularComponentSet_iff, grazingRank_eq_zero_iff]

/-- The regular component subset of the empty index set is empty. -/
@[simp, grind =]
lemma regularComponentSet_empty (n : ℕ) (χ : ι → ℕ → Fin 2) :
    regularComponentSet (∅ : Finset ι) n χ = ∅ := by
  simp [regularComponentSet_def]

/-- Every regular component in `Dynamics.regularComponentSet` belongs to the ambient index set
$I$. -/
lemma regularComponentSet_subset (I : Finset ι) (n : ℕ) (χ : ι → ℕ → Fin 2) :
    regularComponentSet I n χ ⊆ I :=
  Finset.filter_subset _ I

/-- The rank-$r$ grazing fiber $I^{(r)}_n(\chi) = \{i \in I \mid \mathrm{rk}_n(\chi, i) = r\}$ of
components in $I$ whose most recent non-main-strip preimage occurred $r$ steps before $n$. -/
@[expose] def grazingRankFiber (I : Finset ι) (n : ℕ) (χ : ι → ℕ → Fin 2) (r : ℕ) : Finset ι :=
  I.filter fun i ↦ grazingRank n χ i = r

/-- Definitional expansion of `Dynamics.grazingRankFiber`. -/
lemma grazingRankFiber_def (I : Finset ι) (n : ℕ) (χ : ι → ℕ → Fin 2) (r : ℕ) :
    grazingRankFiber I n χ r = I.filter fun i ↦ grazingRank n χ i = r :=
  rfl

/-- Membership characterization for `Dynamics.grazingRankFiber`. -/
@[simp, grind =]
lemma mem_grazingRankFiber_iff {I : Finset ι} {n r : ℕ} {χ : ι → ℕ → Fin 2} {i : ι} :
    i ∈ grazingRankFiber I n χ r ↔ i ∈ I ∧ grazingRank n χ i = r :=
  Finset.mem_filter

/-- Every grazing-rank fiber of the empty index set is empty. -/
@[simp, grind =]
lemma grazingRankFiber_empty (n : ℕ) (χ : ι → ℕ → Fin 2) (r : ℕ) :
    grazingRankFiber (∅ : Finset ι) n χ r = ∅ := by
  simp [grazingRankFiber_def]

/-- Every rank-$r$ grazing fiber `Dynamics.grazingRankFiber` is a subset of the ambient index set
$I$. -/
lemma grazingRankFiber_subset (I : Finset ι) (n : ℕ) (χ : ι → ℕ → Fin 2) (r : ℕ) :
    grazingRankFiber I n χ r ⊆ I :=
  Finset.filter_subset _ I

/-- The rank-$0$ grazing fiber coincides with `Dynamics.regularComponentSet`. -/
lemma grazingRankFiber_zero (I : Finset ι) (n : ℕ) (χ : ι → ℕ → Fin 2) :
    grazingRankFiber I n χ 0 = regularComponentSet I n χ :=
  rfl

/-- Every grazing fiber of rank $r > n$ is empty. -/
lemma grazingRankFiber_eq_empty_of_gt (I : Finset ι) {n r : ℕ} (χ : ι → ℕ → Fin 2) (hr : n < r) :
    grazingRankFiber I n χ r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rw [mem_grazingRankFiber_iff] at hi
  have hle := grazingRank_le n χ i
  omega

/-- Disjointness between `Dynamics.regularComponentSet` and any positive-rank grazing fiber
$I^{(r)}_n(\chi)$ ($r \ge 1$). -/
theorem disjoint_regularComponentSet_grazingRankFiber (I : Finset ι) (n : ℕ)
    (χ : ι → ℕ → Fin 2) {r : ℕ} (hr : 1 ≤ r) :
    Disjoint (regularComponentSet I n χ) (grazingRankFiber I n χ r) := by
  rw [Finset.disjoint_left]
  intro i hreg hfib
  rw [mem_regularComponentSet_iff] at hreg
  rw [mem_grazingRankFiber_iff] at hfib
  omega

/-- Pairwise disjointness of the grazing-rank fibers $r \mapsto I^{(r)}_n(\chi)$ across all
$r \in \mathbb{N}$. -/
theorem pairwiseDisjoint_grazingRankFiber (I : Finset ι) (n : ℕ) (χ : ι → ℕ → Fin 2) :
    (Set.univ : Set ℕ).PairwiseDisjoint (grazingRankFiber I n χ) := by
  intro r₁ _ r₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro i h1 h2
  rw [mem_grazingRankFiber_iff] at h1 h2
  exact hne (h1.2.symm.trans h2.2)

/-- Elementwise partition of $I$ into `Dynamics.regularComponentSet` and
`Dynamics.grazingRankFiber` across $1 \le r \le n$. -/
theorem mem_iff_mem_regularComponentSet_or_grazingRankFiber {I : Finset ι} {n : ℕ}
    {χ : ι → ℕ → Fin 2} {i : ι} :
    i ∈ I ↔ i ∈ regularComponentSet I n χ ∨ ∃ r ∈ Finset.Icc 1 n, i ∈ grazingRankFiber I n χ r := by
  constructor
  · intro hi
    by_cases h0 : grazingRank n χ i = 0
    · exact Or.inl (mem_regularComponentSet_iff.mpr ⟨hi, h0⟩)
    · refine Or.inr ⟨grazingRank n χ i, ?_, mem_grazingRankFiber_iff.mpr ⟨hi, rfl⟩⟩
      have hle := grazingRank_le n χ i
      simp only [Finset.mem_Icc]
      omega
  · rintro (hreg | ⟨r, _, hfib⟩)
    · exact regularComponentSet_subset I n χ hreg
    · exact grazingRankFiber_subset I n χ r hfib

/-- Set-level union identity partitioning $I$ into $I^{\mathrm{reg}}_n(\chi)$ and
$\bigcup_{1 \le r \le n} I^{(r)}_n(\chi)$ without requiring decidable equality on $\iota$. -/
theorem coe_regularComponentSet_union_iUnion_grazingRankFiber (I : Finset ι) (n : ℕ)
    (χ : ι → ℕ → Fin 2) :
    (regularComponentSet I n χ : Set ι) ∪
        (⋃ r ∈ Finset.Icc 1 n, (grazingRankFiber I n χ r : Set ι)) = (I : Set ι) := by
  ext i
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_iUnion, exists_prop]
  exact (mem_iff_mem_regularComponentSet_or_grazingRankFiber (I := I) (n := n) (χ := χ)).symm

/-- `Finset`-level union identity partitioning $I$ into `Dynamics.regularComponentSet` and the
disjoint biUnion of `Dynamics.grazingRankFiber` over `Finset.Icc 1 n`. -/
theorem regularComponentSet_union_biUnion_grazingRankFiber [DecidableEq ι] (I : Finset ι) (n : ℕ)
    (χ : ι → ℕ → Fin 2) :
    regularComponentSet I n χ ∪ (Finset.Icc 1 n).biUnion (grazingRankFiber I n χ) = I := by
  ext i
  simp only [Finset.mem_union, Finset.mem_biUnion]
  exact (mem_iff_mem_regularComponentSet_or_grazingRankFiber (I := I) (n := n) (χ := χ)).symm

/-- Exact additive finite-sum decomposition over the grazing-rank partition:
$\sum_{i \in I} w(i) = \sum_{i \in I^{\mathrm{reg}}_n(\chi)} w(i) +
  \sum_{r=1}^n \sum_{i \in I^{(r)}_n(\chi)} w(i)$. -/
theorem sum_eq_sum_regularComponentSet_add_sum_grazingRankFiber {M : Type*} [AddCommMonoid M]
    (I : Finset ι) (n : ℕ) (χ : ι → ℕ → Fin 2) (w : ι → M) :
    ∑ i ∈ I, w i =
      (∑ i ∈ regularComponentSet I n χ, w i) +
        ∑ r ∈ Finset.Icc 1 n, ∑ i ∈ grazingRankFiber I n χ r, w i := by
  classical
  conv_lhs => rw [← regularComponentSet_union_biUnion_grazingRankFiber I n χ]
  have hdisj_reg :
      Disjoint (regularComponentSet I n χ)
        ((Finset.Icc 1 n).biUnion (grazingRankFiber I n χ)) := by
    rw [Finset.disjoint_biUnion_right]
    intro r hr
    rw [Finset.mem_Icc] at hr
    exact disjoint_regularComponentSet_grazingRankFiber I n χ hr.1
  have hdisj_fib :
      ((Finset.Icc 1 n : Finset ℕ) : Set ℕ).PairwiseDisjoint (grazingRankFiber I n χ) :=
    (pairwiseDisjoint_grazingRankFiber I n χ).subset (Set.subset_univ _)
  rw [Finset.sum_union hdisj_reg, Finset.sum_biUnion hdisj_fib]

/-- Cardinality decomposition of any finite component set $I$ into regular components and rank-$r$
grazing fibers across $1 \le r \le n$. -/
theorem card_eq_card_regularComponentSet_add_sum_card_grazingRankFiber (I : Finset ι) (n : ℕ)
    (χ : ι → ℕ → Fin 2) :
    I.card =
      (regularComponentSet I n χ).card +
        ∑ r ∈ Finset.Icc 1 n, (grazingRankFiber I n χ r).card := by
  simpa using sum_eq_sum_regularComponentSet_add_sum_grazingRankFiber I n χ (fun _ ↦ (1 : ℕ))

end FiberPartition

section NontrivialWitnesses

/-- There exist a nontrivial index type, a main-strip indicator, and a component satisfying
`Dynamics.IsRegularAtStep` at horizon $n = 2$. -/
theorem exists_nontrivial_isRegularAtStep :
    ∃ (ι : Type) (_ : Nontrivial ι) (χ : ι → ℕ → Fin 2) (i : ι), IsRegularAtStep 2 χ i :=
  ⟨ℤ, inferInstance, fun _ _ ↦ 1, 0, fun _ _ ↦ rfl⟩

/-- There exist a nontrivial index type, a main-strip indicator, and a component failing
`Dynamics.IsRegularAtStep` at horizon $n = 2$. -/
theorem exists_nontrivial_not_isRegularAtStep :
    ∃ (ι : Type) (_ : Nontrivial ι) (χ : ι → ℕ → Fin 2) (i : ι), ¬ IsRegularAtStep 2 χ i := by
  refine ⟨ℤ, inferInstance, fun _ _ ↦ 0, 0, ?_⟩
  rw [isRegularAtStep_iff]
  intro h
  have h0 := h 0 (by omega)
  exact absurd h0 (by decide)

/-- There exist a nontrivial index type, a main-strip indicator, and a component satisfying
`Dynamics.IsNearlyGrazingAtStep` at horizon $n = 2$. -/
theorem exists_nontrivial_isNearlyGrazingAtStep :
    ∃ (ι : Type) (_ : Nontrivial ι) (χ : ι → ℕ → Fin 2) (i : ι), IsNearlyGrazingAtStep 2 χ i :=
  ⟨ℤ, inferInstance, fun _ _ ↦ 0, 0, ⟨0, by omega, rfl⟩⟩

/-- There exist a nontrivial index type, a main-strip indicator, and a component failing
`Dynamics.IsNearlyGrazingAtStep` at horizon $n = 2$. -/
theorem exists_nontrivial_not_isNearlyGrazingAtStep :
    ∃ (ι : Type) (_ : Nontrivial ι) (χ : ι → ℕ → Fin 2) (i : ι),
      ¬ IsNearlyGrazingAtStep 2 χ i := by
  refine ⟨ℤ, inferInstance, fun _ _ ↦ 1, 0, ?_⟩
  rw [not_isNearlyGrazingAtStep_iff_isRegularAtStep]
  exact fun _ _ ↦ rfl

/-- Concrete partition example on `ℤ` at horizon $n = 2$ simultaneously populating
`Dynamics.regularComponentSet` and both positive grazing fibers $r = 1$ and $r = 2$. -/
theorem exists_nontrivial_grazingRank_partition :
    ∃ (ι : Type) (_ : Nontrivial ι) (I : Finset ι) (χ : ι → ℕ → Fin 2),
      (regularComponentSet I 2 χ).Nonempty ∧
      (grazingRankFiber I 2 χ 1).Nonempty ∧
      (grazingRankFiber I 2 χ 2).Nonempty := by
  let χ : ℤ → ℕ → Fin 2 := fun i l ↦
    if i = 0 then 1
    else if i = 1 then (if l = 1 then 0 else 1)
    else (if l = 0 then 0 else 1)
  let I : Finset ℤ := {0, 1, 2}
  refine ⟨ℤ, inferInstance, I, χ, ⟨0, ?_⟩, ⟨1, ?_⟩, ⟨2, ?_⟩⟩
  · rw [mem_regularComponentSet_iff_isRegularAtStep]
    exact ⟨by simp [I], fun l _ ↦ by simp [χ]⟩
  · rw [mem_grazingRankFiber_iff]
    refine ⟨by simp [I], ?_⟩
    rw [grazingRank_eq_iff_of_one_le le_rfl]
    exact ⟨by omega, by decide, fun p hp1 hpr ↦ by omega⟩
  · rw [mem_grazingRankFiber_iff]
    refine ⟨by simp [I], ?_⟩
    rw [grazingRank_eq_iff_of_one_le (by omega)]
    refine ⟨le_rfl, by decide, fun p hp1 hpr ↦ ?_⟩
    have hp : p = 1 := by omega
    subst hp
    decide

end NontrivialWitnesses

end Dynamics
