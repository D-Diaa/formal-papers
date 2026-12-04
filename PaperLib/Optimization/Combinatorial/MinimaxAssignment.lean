/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Capacity-Constrained Minimax Bipartite Assignment

This module develops combinatorial optimization theory for capacity-constrained minimax bipartite
assignment under coordinatewise antitone-monotone cost kernels, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given `M` providers with non-increasing quality levels `a 0 ≥ a 1 ≥ ⋯ ≥ a (M - 1)` and integer
capacities `c : Fin M → ℕ`, `N` tasks with non-increasing demand levels
`e 0 ≥ e 1 ≥ ⋯ ≥ e (N - 1)` satisfying `N ≤ ∑ i, c i`, and a bivariate cost kernel `κ a e` that
is antitone in `a` and monotone in `e`, assigning tasks greedily in contiguous capacity blocks
`[prefixCap c i, prefixCap c (i + 1))` minimizes the worst-case task cost over all
capacity-feasible single-provider assignments and over all capacity-constrained binary assignment
matrices.

## Main definitions

* `PaperLib.Optimization.IsAntitoneMonotoneOn`: predicate for a bivariate kernel `κ : α → β → γ`
  that is antitone in its first argument on `s` and monotone in its second argument on `t`.
* `PaperLib.Optimization.IsCapAssignment`: capacity-feasibility predicate for a task-to-provider
  map `σ : Fin N → Fin M`.
* `PaperLib.Optimization.IsBinaryAssignmentMatrix`: capacity-feasibility predicate for a real
  `{0, 1}`-valued assignment matrix `z : Fin M → Fin N → ℝ`.
* `PaperLib.Optimization.assignmentToMatrix`: binary indicator matrix `1_{σ j = i}` of `σ`.
* `PaperLib.Optimization.prefixCap`: cumulative capacity `∑ k < i, c k` of the first `i`
  providers.
* `PaperLib.Optimization.prefixCapAssign`: greedy prefix-capacity block assignment mapping each
  task `j` to the unique provider `i` with `prefixCap c i ≤ j < prefixCap c (i + 1)`.
* `PaperLib.Optimization.prefixCapMatrix`: closed-form binary matrix of `prefixCapAssign`.
* `PaperLib.Optimization.maxAssignmentCost`, `PaperLib.Optimization.maxMatrixAssignmentCost`:
  worst-case cost over a nonempty finite task set `Fin N`.

## Main results

* `PaperLib.Optimization.existsUnique_isCapAssignment_of_isBinaryAssignmentMatrix`,
  `PaperLib.Optimization.isBinaryAssignmentMatrix_iff_exists_assignmentToMatrix`: bijection between
  capacity-constrained binary assignment matrices and capacity-feasible assignment functions.
* `PaperLib.Optimization.existsUnique_prefixCap_interval`,
  `PaperLib.Optimization.isCapAssignment_prefixCapAssign`,
  `PaperLib.Optimization.isBinaryAssignmentMatrix_prefixCapMatrix`: partition and feasibility of
  the greedy prefix-capacity block assignment.
* `PaperLib.Optimization.exists_le_prefixCapAssign_of_isCapAssignment`: pointwise pigeonhole rank
  dominance against any capacity-feasible assignment.
* `PaperLib.Optimization.maxAssignmentCost_prefixCapAssign_le`,
  `PaperLib.Optimization.maxMatrixAssignmentCost_prefixCapMatrix_le`,
  `PaperLib.Optimization.iSup_sum_mul_prefixCapMatrix_le`: global minimax optimality of the greedy
  prefix-capacity assignment and binary matrix.

## References

* R. Burkard, M. Dell'Amico, and S. Martello, *Assignment Problems*, Society for Industrial and
  Applied Mathematics, Philadelphia, PA, 2009, ISBN 978-0-89871-663-4, Zbl 1196.90002.
* R. E. Burkard, B. Klinz, and R. Rudolf, *Perspectives of Monge properties in optimization*,
  Discrete Applied Mathematics **70** (1996), no. 2, 95–161,
  `doi:10.1016/0166-218x(95)00103-x`.
* A. W. Marshall, I. Olkin, and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, New York, 2010, `doi:10.1007/978-0-387-68276-1`.

## Tags

combinatorial optimization, bottleneck assignment, minimax assignment, Monge property,
antitone-monotone kernel, prefix capacity
-/

public section

namespace PaperLib.Optimization

open scoped BigOperators

/-! ### Antitone-monotone bivariate cost kernels -/

section Kernel

variable {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]

/-- A bivariate cost kernel `κ : α → β → γ` is antitone-monotone on `s ×ˢ t` if `a ↦ κ a b` is
antitone on `s` for every `b ∈ t` and `b ↦ κ a b` is monotone on `t` for every `a ∈ s`. -/
@[expose] def IsAntitoneMonotoneOn (s : Set α) (t : Set β) (κ : α → β → γ) : Prop :=
  (∀ b ∈ t, AntitoneOn (fun a ↦ κ a b) s) ∧ (∀ a ∈ s, MonotoneOn (fun b ↦ κ a b) t)

/-- Characterization of `PaperLib.Optimization.IsAntitoneMonotoneOn` by coordinatewise antitonicity
and monotonicity. -/
theorem isAntitoneMonotoneOn_iff (s : Set α) (t : Set β) (κ : α → β → γ) :
    IsAntitoneMonotoneOn s t κ ↔
      (∀ b ∈ t, AntitoneOn (fun a ↦ κ a b) s) ∧ (∀ a ∈ s, MonotoneOn (fun b ↦ κ a b) t) :=
  Iff.rfl

/-- Fixing the second argument `b ∈ t` of an antitone-monotone kernel yields an antitone map on
`s`. -/
lemma IsAntitoneMonotoneOn.antitoneOn_left {s : Set α} {t : Set β} {κ : α → β → γ}
    (hκ : IsAntitoneMonotoneOn s t κ) {b : β} (hb : b ∈ t) :
    AntitoneOn (fun a ↦ κ a b) s :=
  hκ.1 b hb

/-- Fixing the first argument `a ∈ s` of an antitone-monotone kernel yields a monotone map on
`t`. -/
lemma IsAntitoneMonotoneOn.monotoneOn_right {s : Set α} {t : Set β} {κ : α → β → γ}
    (hκ : IsAntitoneMonotoneOn s t κ) {a : α} (ha : a ∈ s) :
    MonotoneOn (fun b ↦ κ a b) t :=
  hκ.2 a ha

/-- Joint comparison for an antitone-monotone kernel: raising the first argument and lowering the
second argument cannot increase the kernel value. -/
theorem IsAntitoneMonotoneOn.le_of_le_of_le {s : Set α} {t : Set β} {κ : α → β → γ}
    (hκ : IsAntitoneMonotoneOn s t κ) {a₁ a₂ : α} (ha₁ : a₁ ∈ s) (ha₂ : a₂ ∈ s)
    (ha : a₂ ≤ a₁) {b₁ b₂ : β} (hb₁ : b₁ ∈ t) (hb₂ : b₂ ∈ t) (hb : b₁ ≤ b₂) :
    κ a₁ b₁ ≤ κ a₂ b₂ :=
  (hκ.1 b₁ hb₁ ha₂ ha₁ ha).trans (hκ.2 a₂ ha₂ hb₁ hb₂ hb)

/-- Restriction of an antitone-monotone kernel to subsets remains antitone-monotone. -/
lemma IsAntitoneMonotoneOn.mono {s s' : Set α} {t t' : Set β} {κ : α → β → γ}
    (hκ : IsAntitoneMonotoneOn s t κ) (hs : s' ⊆ s) (ht : t' ⊆ t) :
    IsAntitoneMonotoneOn s' t' κ :=
  ⟨fun b hb ↦ (hκ.1 b (ht hb)).mono hs, fun a ha ↦ (hκ.2 a (hs ha)).mono ht⟩

end Kernel

/-! ### Capacity-constrained assignments and binary assignment matrices -/

section Assignments

/-- A task-to-provider map `σ : Fin N → Fin M` satisfies capacity vector `c : Fin M → ℕ` if at most
`c i` tasks are assigned to each provider `i`. -/
@[expose] def IsCapAssignment {M N : ℕ} (c : Fin M → ℕ) (σ : Fin N → Fin M) : Prop :=
  ∀ i : Fin M, (Finset.univ.filter fun j : Fin N ↦ σ j = i).card ≤ c i

/-- Characterization of `PaperLib.Optimization.IsCapAssignment` by fiber cardinalities. -/
theorem isCapAssignment_iff {M N : ℕ} (c : Fin M → ℕ) (σ : Fin N → Fin M) :
    IsCapAssignment c σ ↔
      ∀ i : Fin M, (Finset.univ.filter fun j : Fin N ↦ σ j = i).card ≤ c i :=
  Iff.rfl

/-- Fiber cardinality bound for a capacity-feasible assignment. -/
lemma IsCapAssignment.card_filter_le {M N : ℕ} {c : Fin M → ℕ} {σ : Fin N → Fin M}
    (hσ : IsCapAssignment c σ) (i : Fin M) :
    (Finset.univ.filter fun j : Fin N ↦ σ j = i).card ≤ c i :=
  hσ i

/-- A real matrix `z : Fin M → Fin N → ℝ` is a capacity-constrained binary assignment matrix if
every entry lies in `{0, 1}`, each task column sums to `1`, and each provider row sums to at most
`c i`. -/
@[expose] def IsBinaryAssignmentMatrix {M N : ℕ} (c : Fin M → ℕ) (z : Fin M → Fin N → ℝ) : Prop :=
  (∀ i : Fin M, ∀ j : Fin N, z i j = 0 ∨ z i j = 1) ∧
    (∀ j : Fin N, ∑ i : Fin M, z i j = 1) ∧
    (∀ i : Fin M, ∑ j : Fin N, z i j ≤ c i)

/-- Characterization of `PaperLib.Optimization.IsBinaryAssignmentMatrix`. -/
theorem isBinaryAssignmentMatrix_iff {M N : ℕ} (c : Fin M → ℕ)
    (z : Fin M → Fin N → ℝ) :
    IsBinaryAssignmentMatrix c z ↔
      (∀ i : Fin M, ∀ j : Fin N, z i j = 0 ∨ z i j = 1) ∧
        (∀ j : Fin N, ∑ i : Fin M, z i j = 1) ∧
        (∀ i : Fin M, ∑ j : Fin N, z i j ≤ c i) :=
  Iff.rfl

/-- Every entry of a binary assignment matrix is `0` or `1`. -/
lemma IsBinaryAssignmentMatrix.zero_or_one {M N : ℕ} {c : Fin M → ℕ} {z : Fin M → Fin N → ℝ}
    (hz : IsBinaryAssignmentMatrix c z) (i : Fin M) (j : Fin N) :
    z i j = 0 ∨ z i j = 1 :=
  hz.1 i j

/-- Every entry of a binary assignment matrix is nonnegative. -/
lemma IsBinaryAssignmentMatrix.nonneg {M N : ℕ} {c : Fin M → ℕ} {z : Fin M → Fin N → ℝ}
    (hz : IsBinaryAssignmentMatrix c z) (i : Fin M) (j : Fin N) : 0 ≤ z i j := by
  rcases hz.1 i j with h | h <;> linarith

/-- Every task column of a binary assignment matrix sums to `1`. -/
lemma IsBinaryAssignmentMatrix.sum_col {M N : ℕ} {c : Fin M → ℕ} {z : Fin M → Fin N → ℝ}
    (hz : IsBinaryAssignmentMatrix c z) (j : Fin N) : ∑ i : Fin M, z i j = 1 :=
  hz.2.1 j

/-- Every provider row of a binary assignment matrix sums to at most `c i`. -/
lemma IsBinaryAssignmentMatrix.sum_row_le {M N : ℕ} {c : Fin M → ℕ} {z : Fin M → Fin N → ℝ}
    (hz : IsBinaryAssignmentMatrix c z) (i : Fin M) : ∑ j : Fin N, z i j ≤ c i :=
  hz.2.2 i

/-- Existence of a binary assignment matrix forces total task count `N ≤ ∑ i, c i`. -/
theorem IsBinaryAssignmentMatrix.le_sum_cap {M N : ℕ} {c : Fin M → ℕ} {z : Fin M → Fin N → ℝ}
    (hz : IsBinaryAssignmentMatrix c z) : N ≤ ∑ i : Fin M, c i := by
  have hle : (N : ℝ) ≤ ((∑ i : Fin M, c i : ℕ) : ℝ) := by
    calc
      (N : ℝ) = ∑ _j : Fin N, (1 : ℝ) := by simp
      _ = ∑ j : Fin N, ∑ i : Fin M, z i j := by
          refine Finset.sum_congr rfl fun j _ ↦ (hz.sum_col j).symm
      _ = ∑ i : Fin M, ∑ j : Fin N, z i j := Finset.sum_comm
      _ ≤ ∑ i : Fin M, (c i : ℝ) := Finset.sum_le_sum fun i _ ↦ hz.sum_row_le i
      _ = ((∑ i : Fin M, c i : ℕ) : ℝ) := by push_cast; rfl
  exact Nat.cast_le.mp hle

/-- Indicator binary matrix `z i j = 1_{σ j = i}` associated with an assignment `σ`. -/
@[expose] def assignmentToMatrix {M N : ℕ} (σ : Fin N → Fin M) (i : Fin M) (j : Fin N) : ℝ :=
  if σ j = i then 1 else 0

/-- Entrywise formula for `PaperLib.Optimization.assignmentToMatrix`. -/
lemma assignmentToMatrix_apply {M N : ℕ} (σ : Fin N → Fin M)
    (i : Fin M) (j : Fin N) :
    assignmentToMatrix σ i j = if σ j = i then 1 else 0 :=
  rfl

/-- Diagonal evaluation `assignmentToMatrix σ (σ j) j = 1`. -/
@[simp] lemma assignmentToMatrix_apply_self {M N : ℕ} (σ : Fin N → Fin M) (j : Fin N) :
    assignmentToMatrix σ (σ j) j = 1 := by
  simp [assignmentToMatrix_apply]

/-- Off-diagonal evaluation `assignmentToMatrix σ i j = 0` when `σ j ≠ i`. -/
lemma assignmentToMatrix_apply_of_ne {M N : ℕ} {σ : Fin N → Fin M} {i : Fin M} {j : Fin N}
    (h : σ j ≠ i) : assignmentToMatrix σ i j = 0 := by
  simp [assignmentToMatrix_apply, h]

/-- Column sum of `assignmentToMatrix σ` equals `1`. -/
@[simp] lemma sum_assignmentToMatrix_col {M N : ℕ} (σ : Fin N → Fin M) (j : Fin N) :
    ∑ i : Fin M, assignmentToMatrix σ i j = 1 := by
  simp [assignmentToMatrix_apply]

/-- Weighted column sum against `assignmentToMatrix σ` evaluates `f (σ j)`. -/
@[simp] lemma sum_mul_assignmentToMatrix {M N : ℕ} (σ : Fin N → Fin M) (f : Fin M → ℝ)
    (j : Fin N) :
    ∑ i : Fin M, f i * assignmentToMatrix σ i j = f (σ j) := by
  simp [assignmentToMatrix_apply]

/-- Row sum of `assignmentToMatrix σ` equals the cardinality of the fiber `σ⁻¹({i})`. -/
lemma sum_assignmentToMatrix_row {M N : ℕ} (σ : Fin N → Fin M) (i : Fin M) :
    ∑ j : Fin N, assignmentToMatrix σ i j =
      ((Finset.univ.filter fun j : Fin N ↦ σ j = i).card : ℝ) := by
  simp [assignmentToMatrix_apply, Finset.sum_boole]

/-- The binary indicator matrix of a capacity-feasible assignment is a feasible binary assignment
matrix. -/
theorem isBinaryAssignmentMatrix_assignmentToMatrix {M N : ℕ} {c : Fin M → ℕ}
    {σ : Fin N → Fin M} (hσ : IsCapAssignment c σ) :
    IsBinaryAssignmentMatrix c (assignmentToMatrix σ) := by
  refine ⟨fun i j ↦ ?_, fun j ↦ sum_assignmentToMatrix_col σ j, fun i ↦ ?_⟩
  · by_cases h : σ j = i <;> simp [assignmentToMatrix_apply, h]
  · rw [sum_assignmentToMatrix_row]
    exact Nat.cast_le.mpr (hσ i)

/-- Every capacity-constrained binary assignment matrix is the indicator matrix of a unique
capacity-constrained assignment function. -/
theorem existsUnique_isCapAssignment_of_isBinaryAssignmentMatrix {M N : ℕ}
    {c : Fin M → ℕ} {z : Fin M → Fin N → ℝ} (hz : IsBinaryAssignmentMatrix c z) :
    ∃! σ : Fin N → Fin M, IsCapAssignment c σ ∧ z = assignmentToMatrix σ := by
  classical
  -- Step 1: Extract a provider `σ j` with `z (σ j) j = 1` in each task column `j`.
  have hex : ∀ j : Fin N, ∃ i : Fin M, z i j = 1 := by
    intro j
    by_contra hno
    push Not at hno
    have hzero : ∀ i : Fin M, z i j = 0 := fun i ↦ (hz.1 i j).resolve_right (hno i)
    have hsum : ∑ i : Fin M, z i j = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
    linarith [hz.2.1 j]
  let σ : Fin N → Fin M := fun j ↦ Classical.choose (hex j)
  have hσ_one : ∀ j : Fin N, z (σ j) j = 1 := fun j ↦ Classical.choose_spec (hex j)
  -- Step 2: Show all other entries in column `j` vanish and check row capacities.
  have hσ_eq : z = assignmentToMatrix σ := by
    ext i j
    by_cases h : σ j = i
    · subst h; simp [hσ_one j]
    · simp only [assignmentToMatrix_apply, h, ↓reduceIte]
      by_contra hne
      have hi1 : z i j = 1 := (hz.1 i j).resolve_left hne
      have hge : (2 : ℝ) ≤ ∑ k : Fin M, z k j := by
        have hsub : ({σ j, i} : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hz.nonneg k j
        rw [Finset.sum_pair h, hσ_one j, hi1] at hle
        linarith
      linarith [hz.2.1 j]
  have hσ_cap : IsCapAssignment c σ := by
    intro i
    have hle : ((Finset.univ.filter fun j : Fin N ↦ σ j = i).card : ℝ) ≤ c i := by
      rw [← sum_assignmentToMatrix_row σ i, ← hσ_eq]
      exact hz.2.2 i
    exact Nat.cast_le.mp hle
  -- Step 3: Prove uniqueness of `σ`.
  refine ⟨σ, ⟨hσ_cap, hσ_eq⟩, fun τ ⟨_, hτ⟩ ↦ ?_⟩
  ext j
  have h1 : assignmentToMatrix τ (τ j) j = assignmentToMatrix σ (τ j) j := by
    have := congrFun (congrFun hτ (τ j)) j
    simpa [hσ_eq] using this.symm
  simp only [assignmentToMatrix_apply, ↓reduceIte] at h1
  by_cases heq : σ j = τ j
  · exact congrArg Fin.val heq.symm
  · simp [heq] at h1

/-- Equivalence between capacity-constrained binary assignment matrices and capacity-constrained
assignment functions. -/
theorem isBinaryAssignmentMatrix_iff_exists_assignmentToMatrix {M N : ℕ}
    (c : Fin M → ℕ) (z : Fin M → Fin N → ℝ) :
    IsBinaryAssignmentMatrix c z ↔
      ∃ σ : Fin N → Fin M, IsCapAssignment c σ ∧ z = assignmentToMatrix σ :=
  ⟨fun hz ↦ (existsUnique_isCapAssignment_of_isBinaryAssignmentMatrix hz).exists,
    fun ⟨_, hσ, h⟩ ↦ h ▸ isBinaryAssignmentMatrix_assignmentToMatrix hσ⟩

end Assignments

/-! ### Cumulative prefix capacities and greedy block assignment -/

section PrefixCapacity

/-- Cumulative capacity `∑ k < i, c k` of the first `i` providers. -/
@[expose] def prefixCap {M : ℕ} (c : Fin M → ℕ) (i : ℕ) : ℕ :=
  ∑ k : Fin M, if k.1 < i then c k else 0

/-- Base value `prefixCap c 0 = 0`. -/
@[simp, grind =] lemma prefixCap_zero {M : ℕ} (c : Fin M → ℕ) : prefixCap c 0 = 0 := by
  simp [prefixCap]

/-- Recurrence `prefixCap c (i + 1) = prefixCap c i + c i` for `i : Fin M`. -/
@[simp, grind =] lemma prefixCap_succ {M : ℕ} (c : Fin M → ℕ) (i : Fin M) :
    prefixCap c (i.1 + 1) = prefixCap c i.1 + c i := by
  have hite : c i = ∑ k : Fin M, if k = i then c k else 0 := by simp
  rw [prefixCap, prefixCap, hite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = i
  · subst hk; simp
  · have hlt : (k.1 < i.1 + 1) ↔ (k.1 < i.1) := by
      have hne : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
      omega
    simp [hk, hlt]

/-- `prefixCap c` is monotone non-decreasing. -/
theorem prefixCap_mono {M : ℕ} (c : Fin M → ℕ) : Monotone (prefixCap c) := by
  intro a b hab
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs <;> omega

/-- Congruence monotonicity lemma for `prefixCap c`. -/
@[gcongr] lemma prefixCap_le_prefixCap {M : ℕ} (c : Fin M → ℕ) {a b : ℕ} (hab : a ≤ b) :
    prefixCap c a ≤ prefixCap c b :=
  prefixCap_mono c hab

/-- At `i = M`, `prefixCap c M` equals the total capacity `∑ k : Fin M, c k`. -/
@[simp] lemma prefixCap_eq_sum {M : ℕ} (c : Fin M → ℕ) :
    prefixCap c M = ∑ k : Fin M, c k := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [k.isLt]

/-- Every index `j < ∑ k, c k` belongs to `[prefixCap c i, prefixCap c (i + 1))` for a unique
provider `i : Fin M`. -/
theorem existsUnique_prefixCap_interval {M : ℕ} (c : Fin M → ℕ) {j : ℕ}
    (hj : j < ∑ k : Fin M, c k) :
    ∃! i : Fin M, prefixCap c i.1 ≤ j ∧ j < prefixCap c (i.1 + 1) := by
  classical
  have hM : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0
    simp at hj
  let S : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ j < prefixCap c (i.1 + 1)
  have hS : S.Nonempty := by
    let last : Fin M := ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩
    refine ⟨last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hlast : last.1 + 1 = M := Nat.sub_add_cancel hM
    rw [hlast, prefixCap_eq_sum]
    exact hj
  let i : Fin M := S.min' hS
  have hi_mem : i ∈ S := Finset.min'_mem S hS
  have hi_lt : j < prefixCap c (i.1 + 1) := (Finset.mem_filter.mp hi_mem).2
  have hi_ge : prefixCap c i.1 ≤ j := by
    by_cases hi0 : i.1 = 0
    · simp [hi0]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      let prev : Fin M := ⟨m, by omega⟩
      have hprev_lt : prev < i := Fin.lt_def.mpr (by change m < i.1; omega)
      have hprev_not : prev ∉ S := fun hmem ↦
        lt_irrefl _ (lt_of_lt_of_le hprev_lt (Finset.min'_le S prev hmem))
      have hnot : ¬ (j < prefixCap c (prev.1 + 1)) := fun hlt ↦
        hprev_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      have hprev_eq : prev.1 + 1 = i.1 := hm.symm
      rw [← hprev_eq]
      exact Nat.le_of_not_lt hnot
  refine ⟨i, ⟨hi_ge, hi_lt⟩, fun i' hi' ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : prefixCap c (i'.1 + 1) ≤ prefixCap c i.1 :=
      prefixCap_mono c (Fin.mk_lt_mk.mp hlt)
    exact absurd (lt_of_lt_of_le hi'.2 (hle.trans hi_ge)) (lt_irrefl _)
  · have hle : prefixCap c (i.1 + 1) ≤ prefixCap c i'.1 :=
      prefixCap_mono c (Fin.mk_lt_mk.mp hgt)
    exact absurd (lt_of_lt_of_le hi_lt (hle.trans hi'.1)) (lt_irrefl _)

/-- Greedy prefix-capacity block assignment mapping each task `j : Fin N` to the unique provider `i`
with `prefixCap c i ≤ j < prefixCap c (i + 1)`. -/
noncomputable def prefixCapAssign {M N : ℕ} (c : Fin M → ℕ)
    (hcap : N ≤ ∑ k : Fin M, c k) (j : Fin N) : Fin M :=
  Classical.choose (existsUnique_prefixCap_interval c (lt_of_lt_of_le j.isLt hcap))

/-- Lower endpoint bound `prefixCap c (prefixCapAssign c hcap j) ≤ j`. -/
lemma prefixCap_le_of_prefixCapAssign {M N : ℕ} (c : Fin M → ℕ)
    (hcap : N ≤ ∑ k : Fin M, c k) (j : Fin N) :
    prefixCap c (prefixCapAssign c hcap j).1 ≤ j.1 :=
  (Classical.choose_spec
    (existsUnique_prefixCap_interval c (lt_of_lt_of_le j.isLt hcap))).1.1

/-- Strict upper endpoint bound `j < prefixCap c (prefixCapAssign c hcap j + 1)`. -/
lemma lt_prefixCap_succ_of_prefixCapAssign {M N : ℕ} (c : Fin M → ℕ)
    (hcap : N ≤ ∑ k : Fin M, c k) (j : Fin N) :
    j.1 < prefixCap c ((prefixCapAssign c hcap j).1 + 1) :=
  (Classical.choose_spec
    (existsUnique_prefixCap_interval c (lt_of_lt_of_le j.isLt hcap))).1.2

/-- Exact interval characterization
`prefixCapAssign c hcap j = i ↔ prefixCap c i ≤ j < prefixCap c (i + 1)`. -/
theorem prefixCapAssign_eq_iff {M N : ℕ} (c : Fin M → ℕ)
    (hcap : N ≤ ∑ k : Fin M, c k) (j : Fin N) (i : Fin M) :
    prefixCapAssign c hcap j = i ↔
      prefixCap c i.1 ≤ j.1 ∧ j.1 < prefixCap c (i.1 + 1) := by
  refine ⟨fun h ↦ h ▸ ⟨prefixCap_le_of_prefixCapAssign c hcap j,
      lt_prefixCap_succ_of_prefixCapAssign c hcap j⟩, fun hi ↦ ?_⟩
  exact (existsUnique_prefixCap_interval c (lt_of_lt_of_le j.isLt hcap)).unique
    ⟨prefixCap_le_of_prefixCapAssign c hcap j, lt_prefixCap_succ_of_prefixCapAssign c hcap j⟩ hi

/-- Characterization of assignment to provider `0`: `prefixCapAssign c hcap j = 0 ↔ j < c 0`. -/
theorem prefixCapAssign_zero_iff {M N : ℕ} (hM : 0 < M) (c : Fin M → ℕ)
    (hcap : N ≤ ∑ k : Fin M, c k) (j : Fin N) :
    prefixCapAssign c hcap j = ⟨0, hM⟩ ↔ j.1 < c ⟨0, hM⟩ := by
  rw [prefixCapAssign_eq_iff, prefixCap_succ]
  simp

/-- Characterization of assignment to provider `m + 1`:
`prefixCap c (m + 1) ≤ j ∧ j < prefixCap c (m + 2)`. -/
theorem prefixCapAssign_succ_iff {M N : ℕ} (c : Fin M → ℕ)
    (hcap : N ≤ ∑ k : Fin M, c k) (j : Fin N) (m : ℕ) (hm : m + 1 < M) :
    prefixCapAssign c hcap j = ⟨m + 1, hm⟩ ↔
      prefixCap c (m + 1) ≤ j.1 ∧ j.1 < prefixCap c (m + 1) + c ⟨m + 1, hm⟩ := by
  rw [prefixCapAssign_eq_iff, prefixCap_succ]

/-- Explicit closed-form binary matrix
`z* i j = 1` iff `prefixCap c i ≤ j < prefixCap c (i + 1)`. -/
@[expose] def prefixCapMatrix {M N : ℕ} (c : Fin M → ℕ) (i : Fin M) (j : Fin N) : ℝ :=
  if prefixCap c i.1 ≤ j.1 ∧ j.1 < prefixCap c (i.1 + 1) then 1 else 0

/-- Entrywise formula for `PaperLib.Optimization.prefixCapMatrix`. -/
lemma prefixCapMatrix_apply {M N : ℕ} (c : Fin M → ℕ) (i : Fin M) (j : Fin N) :
    prefixCapMatrix c i j =
      if prefixCap c i.1 ≤ j.1 ∧ j.1 < prefixCap c (i.1 + 1) then 1 else 0 :=
  rfl

/-- When `N ≤ ∑ k, c k`, `prefixCapMatrix c` equals
`assignmentToMatrix (prefixCapAssign c hcap)`. -/
theorem prefixCapMatrix_eq_assignmentToMatrix {M N : ℕ} (c : Fin M → ℕ)
    (hcap : N ≤ ∑ k : Fin M, c k) :
    prefixCapMatrix c = assignmentToMatrix (prefixCapAssign c hcap) := by
  ext i j
  simp only [prefixCapMatrix_apply, assignmentToMatrix_apply, prefixCapAssign_eq_iff c hcap j i]

/-- The greedy prefix-capacity assignment `prefixCapAssign c hcap` satisfies capacity `c`. -/
theorem isCapAssignment_prefixCapAssign {M N : ℕ} (c : Fin M → ℕ)
    (hcap : N ≤ ∑ k : Fin M, c k) :
    IsCapAssignment c (prefixCapAssign c hcap) := by
  intro i
  let f : Fin N → ℕ := fun j ↦ j.1 - prefixCap c i.1
  have hinj : Set.InjOn f (Finset.univ.filter fun j : Fin N ↦ prefixCapAssign c hcap j = i) := by
    intro j₁ hj₁ j₂ hj₂ hEq
    have h₁ := (prefixCapAssign_eq_iff c hcap j₁ i).mp (Finset.mem_filter.mp hj₁).2
    have h₂ := (prefixCapAssign_eq_iff c hcap j₂ i).mp (Finset.mem_filter.mp hj₂).2
    exact Fin.ext (by dsimp [f] at hEq; omega)
  have himg : (Finset.univ.filter fun j : Fin N ↦ prefixCapAssign c hcap j = i).image f ⊆
      Finset.range (c i) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hj_int := (prefixCapAssign_eq_iff c hcap j i).mp (Finset.mem_filter.mp hj).2
    rw [prefixCap_succ] at hj_int
    exact Finset.mem_range.mpr (by dsimp [f]; omega)
  calc
    (Finset.univ.filter fun j : Fin N ↦ prefixCapAssign c hcap j = i).card
      = ((Finset.univ.filter fun j : Fin N ↦ prefixCapAssign c hcap j = i).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (c i)).card := Finset.card_le_card himg
    _ = c i := Finset.card_range (c i)

/-- The closed-form prefix-capacity matrix `prefixCapMatrix c` is a feasible binary assignment
matrix whenever `N ≤ ∑ k, c k`. -/
theorem isBinaryAssignmentMatrix_prefixCapMatrix {M N : ℕ} (c : Fin M → ℕ)
    (hcap : N ≤ ∑ k : Fin M, c k) :
    IsBinaryAssignmentMatrix c (prefixCapMatrix (N := N) c) := by
  rw [prefixCapMatrix_eq_assignmentToMatrix c hcap]
  exact isBinaryAssignmentMatrix_assignmentToMatrix (isCapAssignment_prefixCapAssign c hcap)

end PrefixCapacity

/-! ### Pigeonhole rank dominance and minimax optimality -/

section MinimaxOptimality

/-- Pointwise pigeonhole rank dominance: for any capacity-feasible assignment `σ` and any task `j`,
some task `u ≤ j` is assigned to a provider `σ u ≥ prefixCapAssign c hcap j`. -/
theorem exists_le_prefixCapAssign_of_isCapAssignment {M N : ℕ} {c : Fin M → ℕ}
    (hcap : N ≤ ∑ k : Fin M, c k) {σ : Fin N → Fin M} (hσ : IsCapAssignment c σ) (j : Fin N) :
    ∃ u : Fin N, u.1 ≤ j.1 ∧ prefixCapAssign c hcap j ≤ σ u := by
  by_contra hno
  push Not at hno
  let iStar : Fin M := prefixCapAssign c hcap j
  let prefTasks : Finset (Fin N) := Finset.univ.filter fun u : Fin N ↦ u.1 ≤ j.1
  let lowProvs : Finset (Fin M) := Finset.univ.filter fun k : Fin M ↦ k < iStar
  have hsub :
      prefTasks ⊆ lowProvs.biUnion (fun k ↦ Finset.univ.filter fun u : Fin N ↦ σ u = k) := by
    intro u hu
    have huj : u.1 ≤ j.1 := (Finset.mem_filter.mp hu).2
    exact Finset.mem_biUnion.mpr ⟨σ u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno u huj⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hcard_pref : prefTasks.card = j.1 + 1 := by
    let g : Fin (j.1 + 1) → Fin N := fun m ↦ ⟨m.1, by omega⟩
    have hbij : prefTasks = Finset.univ.image g := by
      ext u
      simp only [prefTasks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hu ↦ ⟨⟨u.1, Nat.lt_succ_of_le hu⟩, Fin.ext rfl⟩, ?_⟩
      rintro ⟨m, rfl⟩
      exact Nat.lt_succ_iff.mp m.isLt
    have hinj : Function.Injective g := fun a b hab ↦ Fin.ext (by simpa [g] using hab)
    rw [hbij, Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
  have hcard_union :
      (lowProvs.biUnion (fun k ↦ Finset.univ.filter fun u : Fin N ↦ σ u = k)).card ≤
        prefixCap c iStar.1 := by
    calc
      (lowProvs.biUnion (fun k ↦ Finset.univ.filter fun u : Fin N ↦ σ u = k)).card
        ≤ ∑ k ∈ lowProvs, (Finset.univ.filter fun u : Fin N ↦ σ u = k).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ k ∈ lowProvs, c k := Finset.sum_le_sum fun k _ ↦ hσ k
      _ = ∑ k : Fin M, if k.1 < iStar.1 then c k else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Fin.lt_def]
      _ = prefixCap c iStar.1 := rfl
  have hle_j : prefixCap c iStar.1 ≤ j.1 := prefixCap_le_of_prefixCapAssign c hcap j
  have hle_card := Finset.card_le_card hsub
  omega

/-- Worst-case cost of a functional assignment `σ : Fin N → Fin M` over nonempty task set
`Fin N`. -/
@[expose] def maxAssignmentCost {M N : ℕ} [NeZero N] {α β γ : Type*} [LinearOrder γ]
    (κ : α → β → γ) (a : Fin M → α) (e : Fin N → β) (σ : Fin N → Fin M) : γ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin N ↦ κ (a (σ j)) (e j)

/-- Worst-case row-weighted cost of a binary assignment matrix `z : Fin M → Fin N → ℝ` over
nonempty task set `Fin N`. -/
@[expose] def maxMatrixAssignmentCost {M N : ℕ} [NeZero N] {α β : Type*}
    (κ : α → β → ℝ) (a : Fin M → α) (e : Fin N → β) (z : Fin M → Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin N ↦ ∑ i : Fin M, κ (a i) (e j) * z i j

/-- Matrix minimax cost evaluated at `assignmentToMatrix σ` equals `maxAssignmentCost κ a e σ`. -/
@[simp] theorem maxMatrixAssignmentCost_assignmentToMatrix {M N : ℕ} [NeZero N] {α β : Type*}
    (κ : α → β → ℝ) (a : Fin M → α) (e : Fin N → β) (σ : Fin N → Fin M) :
    maxMatrixAssignmentCost κ a e (assignmentToMatrix σ) = maxAssignmentCost κ a e σ := by
  simp only [maxMatrixAssignmentCost, maxAssignmentCost]
  congr 1
  ext j
  exact sum_mul_assignmentToMatrix σ (fun i ↦ κ (a i) (e j)) j

/-- Global minimax optimality of the greedy prefix-capacity assignment `prefixCapAssign` over all
capacity-feasible assignments `σ` when `a` and `e` are antitone and `κ` is antitone-monotone. -/
theorem maxAssignmentCost_prefixCapAssign_le {M N : ℕ} [NeZero N] {α β γ : Type*}
    [Preorder α] [Preorder β] [LinearOrder γ]
    {s : Set α} {t : Set β} {κ : α → β → γ} (hκ : IsAntitoneMonotoneOn s t κ)
    {a : Fin M → α} (ha_anti : Antitone a) (ha_mem : ∀ i : Fin M, a i ∈ s)
    {e : Fin N → β} (he_anti : Antitone e) (he_mem : ∀ j : Fin N, e j ∈ t)
    {c : Fin M → ℕ} (hcap : N ≤ ∑ k : Fin M, c k)
    {σ : Fin N → Fin M} (hσ : IsCapAssignment c σ) :
    maxAssignmentCost κ a e (prefixCapAssign c hcap) ≤ maxAssignmentCost κ a e σ := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
  obtain ⟨u, huj, hi_le⟩ := exists_le_prefixCapAssign_of_isCapAssignment hcap hσ j
  have hcost_le : κ (a (prefixCapAssign c hcap j)) (e j) ≤ κ (a (σ u)) (e u) :=
    hκ.le_of_le_of_le (ha_mem _) (ha_mem _) (ha_anti hi_le) (he_mem _) (he_mem _) (he_anti huj)
  exact hcost_le.trans (Finset.le_sup' (fun k : Fin N ↦ κ (a (σ k)) (e k)) (Finset.mem_univ u))

/-- Global minimax optimality of the closed-form prefix-capacity matrix `prefixCapMatrix c` over all
capacity-constrained binary assignment matrices `z`. -/
theorem maxMatrixAssignmentCost_prefixCapMatrix_le {M N : ℕ} [NeZero N] {α β : Type*}
    [Preorder α] [Preorder β]
    {s : Set α} {t : Set β} {κ : α → β → ℝ} (hκ : IsAntitoneMonotoneOn s t κ)
    {a : Fin M → α} (ha_anti : Antitone a) (ha_mem : ∀ i : Fin M, a i ∈ s)
    {e : Fin N → β} (he_anti : Antitone e) (he_mem : ∀ j : Fin N, e j ∈ t)
    {c : Fin M → ℕ} (hcap : N ≤ ∑ k : Fin M, c k)
    {z : Fin M → Fin N → ℝ} (hz : IsBinaryAssignmentMatrix c z) :
    maxMatrixAssignmentCost κ a e (prefixCapMatrix (N := N) c) ≤
      maxMatrixAssignmentCost κ a e z := by
  obtain ⟨σ, hσ, rfl⟩ := (existsUnique_isCapAssignment_of_isBinaryAssignmentMatrix hz).exists
  rw [prefixCapMatrix_eq_assignmentToMatrix c hcap, maxMatrixAssignmentCost_assignmentToMatrix,
    maxMatrixAssignmentCost_assignmentToMatrix]
  exact maxAssignmentCost_prefixCapAssign_le hκ ha_anti ha_mem he_anti he_mem hcap hσ

/-- `iSup` formulation of global minimax optimality (valid for all `N : ℕ`, including `N = 0`). -/
theorem iSup_sum_mul_prefixCapMatrix_le {M N : ℕ} {α β : Type*}
    [Preorder α] [Preorder β]
    {s : Set α} {t : Set β} {κ : α → β → ℝ} (hκ : IsAntitoneMonotoneOn s t κ)
    {a : Fin M → α} (ha_anti : Antitone a) (ha_mem : ∀ i : Fin M, a i ∈ s)
    {e : Fin N → β} (he_anti : Antitone e) (he_mem : ∀ j : Fin N, e j ∈ t)
    {c : Fin M → ℕ} (hcap : N ≤ ∑ k : Fin M, c k)
    {z : Fin M → Fin N → ℝ} (hz : IsBinaryAssignmentMatrix c z) :
    (⨆ j : Fin N, ∑ i : Fin M, κ (a i) (e j) * prefixCapMatrix c i j) ≤
      (⨆ j : Fin N, ∑ i : Fin M, κ (a i) (e j) * z i j) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have : NeZero N := ⟨Nat.ne_of_gt hN⟩
    obtain ⟨σ, hσ, rfl⟩ := (existsUnique_isCapAssignment_of_isBinaryAssignmentMatrix hz).exists
    rw [prefixCapMatrix_eq_assignmentToMatrix c hcap]
    simp only [sum_mul_assignmentToMatrix]
    refine ciSup_le fun j ↦ ?_
    obtain ⟨u, huj, hi_le⟩ := exists_le_prefixCapAssign_of_isCapAssignment hcap hσ j
    have hcost_le := hκ.le_of_le_of_le (ha_mem _) (ha_mem _) (ha_anti hi_le)
      (he_mem _) (he_mem _) (he_anti huj)
    have hbdd : BddAbove (Set.range fun k : Fin N ↦ κ (a (σ k)) (e k)) :=
      ⟨maxAssignmentCost κ a e σ, by
        rintro _ ⟨k, rfl⟩
        exact Finset.le_sup' (fun m : Fin N ↦ κ (a (σ m)) (e m)) (Finset.mem_univ k)⟩
    exact hcost_le.trans (le_ciSup hbdd u)

end MinimaxOptimality

/-! ### Worked example -/

section Examples

private lemma prefixCap_two_two_two (k : ℕ) :
    prefixCap ![2, 2, 2] k =
      (if 0 < k then 2 else 0) + (if 1 < k then 2 else 0) + (if 2 < k then 2 else 0) := by
  rw [prefixCap, Fin.sum_univ_three]
  rfl

private def fin35PrefixWitness : Fin 3 → Fin 5 → ℝ :=
  prefixCapMatrix ![2, 2, 2]

private theorem fin35PrefixWitness_feasible :
    IsBinaryAssignmentMatrix ![2, 2, 2] fin35PrefixWitness :=
  isBinaryAssignmentMatrix_prefixCapMatrix ![2, 2, 2] (by decide)

private theorem fin35PrefixWitness_eval :
    fin35PrefixWitness 0 0 = 1 ∧ fin35PrefixWitness 0 1 = 1 ∧
      fin35PrefixWitness 0 2 = 0 ∧ fin35PrefixWitness 1 2 = 1 ∧
      fin35PrefixWitness 1 3 = 1 ∧ fin35PrefixWitness 2 4 = 1 := by
  simp [fin35PrefixWitness, prefixCapMatrix_apply, prefixCap_two_two_two, Fin.sum_univ_three]

private theorem fin35InvertedAssign_strict_suboptimal :
    let κ : ℝ → ℝ → ℝ := fun a e ↦ e * (1 - a)
    let a : Fin 3 → ℝ := ![0.9, 0.7, 0.5]
    let e : Fin 5 → ℝ := ![0.8, 0.6, 0.4, 0.2, 0.1]
    let σBad : Fin 5 → Fin 3 := ![2, 0, 0, 1, 1]
    IsCapAssignment ![2, 2, 2] σBad ∧
      maxMatrixAssignmentCost κ a e fin35PrefixWitness <
        maxMatrixAssignmentCost κ a e (assignmentToMatrix σBad) := by
  intro κ a e σBad
  have hcap : IsCapAssignment ![2, 2, 2] σBad := by
    intro i
    fin_cases i <;> decide
  refine ⟨hcap, ?_⟩
  rw [maxMatrixAssignmentCost_assignmentToMatrix]
  have hopt : maxMatrixAssignmentCost κ a e fin35PrefixWitness ≤ (0.12 : ℝ) := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    rw [Fin.sum_univ_three]
    fin_cases j <;>
    · simp only [fin35PrefixWitness, prefixCapMatrix_apply, prefixCap_two_two_two, a, e, κ]
      norm_num
  have hbad : (0.4 : ℝ) ≤ maxAssignmentCost κ a e σBad := by
    have h0 := Finset.le_sup' (fun j : Fin 5 ↦ κ (a (σBad j)) (e j)) (Finset.mem_univ (0 : Fin 5))
    dsimp only [κ, a, e, σBad] at h0 ⊢
    norm_num at h0 ⊢
    exact h0
  linarith

end Examples

end PaperLib.Optimization
