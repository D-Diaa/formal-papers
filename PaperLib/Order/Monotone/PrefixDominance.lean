/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix-Sum Dominance and Positive Decreasing Cones

This module develops the prefix-sum partial order `PaperLib.Order.PrefixDom` on finite sequences
`Fin k → α`, its minimal-element antichain structure on finite sets, Abel summation duality
against the cone `PaperLib.Order.IsPosStrictAnti` of positive strictly decreasing weight vectors in
`Fin k → ℝ`, a general antichain-chain-cover cardinality bound, and a `2 * n` upper bound
(with sharp `1 ≤ n` guard) on `PrefixDom`-antichains in the discrete 2D $\ell^1$-ball
`Combinatorics.Grid.intL1Ball 0 n` via chain decomposition. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Order.PrefixDom`: prefix-sum partial order on `Fin k → α` defined by pointwise
  comparison `∑ i ∈ Finset.Iic t, a i ≤ ∑ i ∈ Finset.Iic t, b i` for all `t : Fin k`.
* `PaperLib.Order.IsMinimalPrefixDom`, `PaperLib.Order.minimalPrefixDomFinset`: minimal elements
  of a subset or finset under `PaperLib.Order.PrefixDom`.
* `PaperLib.Order.IsPosStrictAnti`: the dual cone of strictly positive, strictly decreasing
  weight vectors in `Fin k → ℝ`.
* `PaperLib.Order.l1SphereChain1`, `PaperLib.Order.l1SphereChain2`: the two planar $\ell^1$-sphere
  chains partitioning nonzero lattice points of fixed $\ell^1$-norm in `Fin 2 → ℤ`.

## Main results

* `PaperLib.Order.prefixDom_refl`, `PaperLib.Order.prefixDom_trans`,
  `PaperLib.Order.prefixDom_antisymm`, `PaperLib.Order.prefixDom_add`,
  `PaperLib.Order.prefixDom_neg_iff`, `PaperLib.Order.prefixDom_of_le`,
  `PaperLib.Order.prefixDom_fin_two_iff`: order, algebraic, decidability, and planar properties of
  `PaperLib.Order.PrefixDom`.
* `PaperLib.Order.isAntichain_isMinimalPrefixDom`, `PaperLib.Order.exists_isMinimalPrefixDom_le`,
  `PaperLib.Order.isAntichain_minimalPrefixDomFinset`: antichain and existence properties of
  prefix-minimal elements on finite sets.
* `PaperLib.Order.sum_mul_eq_prefix_sum_mul_diff`,
  `PaperLib.Order.sum_mul_eq_prefix_sum_mul_diff_succ`: discrete Abel summation by parts.
* `PaperLib.Order.prefixDom_iff_forall_sum_mul_le`,
  `PaperLib.Order.prefixDom_int_iff_forall_sum_mul_le`,
  `PaperLib.Order.forall_sum_mul_pos_iff_minimal`: cone duality over `ℝ` and `ℤ` and
  minimal-element reduction for strict positivity of linear functionals.
* `PaperLib.Order.card_le_card_of_isChain_cover`, `PaperLib.Order.card_intL1Ball_le`,
  `PaperLib.Order.isChain_l1SphereChain1`, `PaperLib.Order.isChain_l1SphereChain2`,
  `PaperLib.Order.isChain_insert_zero_l1SphereChain1_one`,
  `PaperLib.Order.card_le_two_mul_of_isAntichain_intL1Ball_erase_zero`,
  `PaperLib.Order.card_le_two_mul_of_isAntichain_intL1Ball`,
  `PaperLib.Order.card_minimalPrefixDom_subset_intL1Ball_erase_zero_le`,
  `PaperLib.Order.card_minimalPrefixDom_intL1Ball_le`: chain-cover bound and the `2 * n`
  upper bound (with sharp `1 ≤ n` guard) on `PrefixDom`-antichains and minimal sets in
  `Combinatorics.Grid.intL1Ball 0 n`.

## References

* A. W. Marshall, D. W. Walkup, and R. J.-B. Wets, *Order-preserving functions: Applications to
  majorization and order statistics*, *Pacific J. Math.* **23** (1967), 569–584,
  `doi:10.2140/pjm.1967.23.569`.
* A. W. Marshall, I. Olkin, and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer Series in Statistics, Springer, 2010,
  `doi:10.1007/978-0-387-68276-1`.
* R. P. Dilworth, *A decomposition theorem for partially ordered sets*, *Ann. of Math.* (2) **51**
  (1950), 161–166, `doi:10.2307/1969503`.

## Tags

prefix-sum dominance, majorization, Abel summation, cone duality, antichain, chain cover
-/

public section

namespace PaperLib.Order

open Combinatorics.Grid

section PrefixDom

/-- Prefix-sum dominance on `Fin k → α`: `PrefixDom a b` holds if every prefix sum
`∑ i ∈ Finset.Iic t, a i` is at most `∑ i ∈ Finset.Iic t, b i`. -/
@[expose] def PrefixDom {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α] (a b : Fin k → α) : Prop :=
  ∀ t : Fin k, ∑ i ∈ Finset.Iic t, a i ≤ ∑ i ∈ Finset.Iic t, b i

/-- Definitional equality for `PaperLib.Order.PrefixDom`. -/
lemma prefixDom_def {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α] (a b : Fin k → α) :
    PrefixDom a b = (∀ t : Fin k, ∑ i ∈ Finset.Iic t, a i ≤ ∑ i ∈ Finset.Iic t, b i) :=
  rfl

/-- Unfolding equivalence characterizing `PaperLib.Order.PrefixDom a b` by all prefix sums. -/
@[grind =]
lemma prefixDom_iff {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α] {a b : Fin k → α} :
    PrefixDom a b ↔ ∀ t : Fin k, ∑ i ∈ Finset.Iic t, a i ≤ ∑ i ∈ Finset.Iic t, b i :=
  Iff.rfl

/-- Prefix-sum inequality at index `t` extracted from `PaperLib.Order.PrefixDom a b`. -/
theorem PrefixDom.sum_Iic_le {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α] {a b : Fin k → α}
    (h : PrefixDom a b) (t : Fin k) : ∑ i ∈ Finset.Iic t, a i ≤ ∑ i ∈ Finset.Iic t, b i :=
  h t

private lemma sum_Iic_eq_singleton_of_val_eq_zero {k : ℕ} {α : Type*} [AddCommMonoid α]
    (a : Fin k → α) {t : Fin k} (ht : t.val = 0) :
    ∑ i ∈ Finset.Iic t, a i = a t := by
  have hset : Finset.Iic t = {t} := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]
    omega
  rw [hset, Finset.sum_singleton]

private lemma sum_Iic_eq_add_pred_of_val_pos {k : ℕ} {α : Type*} [AddCommMonoid α]
    (a : Fin k → α) {t : Fin k} (ht : 0 < t.val) :
    ∑ i ∈ Finset.Iic t, a i =
      a t + ∑ i ∈ Finset.Iic (⟨t.val - 1, by omega⟩ : Fin k), a i := by
  let s : Fin k := ⟨t.val - 1, by omega⟩
  have hnot : t ∉ Finset.Iic s := by
    simp only [Finset.mem_Iic, Fin.le_def, s]
    omega
  have hset : Finset.Iic t = insert t (Finset.Iic s) := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def, s]
    omega
  rw [hset, Finset.sum_insert hnot]

/-- Reflexivity of `PaperLib.Order.PrefixDom` under a reflexive relation `≤`. -/
theorem prefixDom_refl {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α]
    [Std.Refl (· ≤ · : α → α → Prop)] (a : Fin k → α) : PrefixDom a a :=
  fun _ ↦ refl_of (· ≤ ·) _

/-- Transitivity of `PaperLib.Order.PrefixDom` under a transitive relation `≤`. -/
theorem prefixDom_trans {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α]
    [IsTrans α (· ≤ ·)] {a b c : Fin k → α} (hab : PrefixDom a b) (hbc : PrefixDom b c) :
    PrefixDom a c :=
  fun t ↦ trans_of (· ≤ ·) (hab t) (hbc t)

/-- Antisymmetry of `PaperLib.Order.PrefixDom` over an ordered additive commutative group. -/
theorem prefixDom_antisymm {k : ℕ} {α : Type*} [AddCommGroup α] [PartialOrder α]
    {a b : Fin k → α} (hab : PrefixDom a b) (hba : PrefixDom b a) : a = b := by
  have heq : ∀ t : Fin k, ∑ i ∈ Finset.Iic t, a i = ∑ i ∈ Finset.Iic t, b i :=
    fun t ↦ le_antisymm (hab t) (hba t)
  funext t
  by_cases ht : t.val = 0
  · simpa only [sum_Iic_eq_singleton_of_val_eq_zero _ ht] using heq t
  · have hpos : 0 < t.val := Nat.pos_of_ne_zero ht
    let s : Fin k := ⟨t.val - 1, by omega⟩
    have ht' := heq t
    have hs' := heq s
    rw [sum_Iic_eq_add_pred_of_val_pos a hpos, sum_Iic_eq_add_pred_of_val_pos b hpos] at ht'
    change a t + ∑ i ∈ Finset.Iic s, a i = b t + ∑ i ∈ Finset.Iic s, b i at ht'
    rw [hs'] at ht'
    exact add_right_cancel ht'

/-- Reflexivity instance for `PaperLib.Order.PrefixDom`. -/
instance instIsReflPrefixDom {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α]
    [Std.Refl (· ≤ · : α → α → Prop)] :
    Std.Refl (PrefixDom (k := k) (α := α)) where
  refl := prefixDom_refl

/-- Transitivity instance for `PaperLib.Order.PrefixDom`. -/
instance instIsTransPrefixDom {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α]
    [IsTrans α (· ≤ ·)] :
    IsTrans (Fin k → α) (PrefixDom (k := k) (α := α)) where
  trans _ _ _ := prefixDom_trans

/-- Antisymmetry instance for `PaperLib.Order.PrefixDom`. -/
instance instIsAntisymmPrefixDom {k : ℕ} {α : Type*} [AddCommGroup α] [PartialOrder α] :
    Std.Antisymm (PrefixDom (k := k) (α := α)) where
  antisymm _ _ := prefixDom_antisymm

/-- `PaperLib.Order.PrefixDom` is compatible with pointwise addition. -/
theorem prefixDom_add {k : ℕ} {α : Type*} [AddCommMonoid α] [Preorder α] [IsOrderedAddMonoid α]
    {a₁ a₂ b₁ b₂ : Fin k → α} (h₁ : PrefixDom a₁ b₁) (h₂ : PrefixDom a₂ b₂) :
    PrefixDom (a₁ + a₂) (b₁ + b₂) := by
  intro t
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  exact add_le_add (h₁ t) (h₂ t)

/-- Negation reverses `PaperLib.Order.PrefixDom`. -/
theorem prefixDom_neg_iff {k : ℕ} {α : Type*} [AddCommGroup α] [Preorder α]
    [IsOrderedAddMonoid α] {a b : Fin k → α} :
    PrefixDom (-a) (-b) ↔ PrefixDom b a := by
  simp only [prefixDom_iff, Pi.neg_apply, Finset.sum_neg_distrib, neg_le_neg_iff]

/-- Characterization of `PaperLib.Order.PrefixDom a 0` by nonpositivity of every prefix sum. -/
theorem prefixDom_zero_iff {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α] {a : Fin k → α} :
    PrefixDom a 0 ↔ ∀ t : Fin k, ∑ i ∈ Finset.Iic t, a i ≤ 0 := by
  simp only [prefixDom_iff, Pi.zero_apply, Finset.sum_const_zero]

/-- Characterization of `PaperLib.Order.PrefixDom 0 b` by nonnegativity of every prefix sum. -/
theorem zero_prefixDom_iff {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α] {b : Fin k → α} :
    PrefixDom 0 b ↔ ∀ t : Fin k, 0 ≤ ∑ i ∈ Finset.Iic t, b i := by
  simp only [prefixDom_iff, Pi.zero_apply, Finset.sum_const_zero]

/-- `PaperLib.Order.PrefixDom a b` is equivalent to `PaperLib.Order.PrefixDom (a - b) 0`. -/
theorem prefixDom_sub_zero_iff {k : ℕ} {α : Type*} [AddCommGroup α] [Preorder α]
    [IsOrderedAddMonoid α] {a b : Fin k → α} :
    PrefixDom (a - b) 0 ↔ PrefixDom a b := by
  rw [prefixDom_zero_iff]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, sub_nonpos, prefixDom_iff]

/-- `PaperLib.Order.PrefixDom a b` is equivalent to `PaperLib.Order.PrefixDom 0 (b - a)`. -/
theorem zero_prefixDom_sub_iff {k : ℕ} {α : Type*} [AddCommGroup α] [Preorder α]
    [IsOrderedAddMonoid α] {a b : Fin k → α} :
    PrefixDom 0 (b - a) ↔ PrefixDom a b := by
  rw [zero_prefixDom_iff]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, sub_nonneg, prefixDom_iff]

/-- Pointwise inequality `a ≤ b` implies `PaperLib.Order.PrefixDom a b`. -/
theorem prefixDom_of_le {k : ℕ} {α : Type*} [AddCommMonoid α] [Preorder α]
    [IsOrderedAddMonoid α] {a b : Fin k → α} (h : a ≤ b) : PrefixDom a b :=
  fun _ ↦ Finset.sum_le_sum fun i _ ↦ h i

/-- Decidability of `PaperLib.Order.PrefixDom` whenever `≤` on `α` is decidable. -/
instance instDecidableRelPrefixDom {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α]
    [DecidableLE α] : DecidableRel (PrefixDom (k := k) (α := α)) :=
  fun _ _ ↦ Fintype.decidableForallFintype

/-- Explicit characterization of `PaperLib.Order.PrefixDom` on pairs `Fin 2 → α`. -/
theorem prefixDom_fin_two_iff {α : Type*} [AddCommMonoid α] [LE α] {a b : Fin 2 → α} :
    PrefixDom a b ↔ a 0 ≤ b 0 ∧ a 0 + a 1 ≤ b 0 + b 1 := by
  have h0 : Finset.Iic (0 : Fin 2) = {0} := by decide
  have h1 : Finset.Iic (1 : Fin 2) = {0, 1} := by decide
  rw [prefixDom_iff, Fin.forall_fin_two, h0, h1]
  simp only [Finset.sum_singleton, Finset.mem_singleton, Fin.zero_eq_one_iff,
    Nat.reduceEqDiff, not_false_eq_true, Finset.sum_insert]

end PrefixDom

section MinimalElements

/-- An element `a` is prefix-minimal in `S` if `a ∈ S` and no distinct element of `S`
prefix-dominates `a`. -/
@[expose] def IsMinimalPrefixDom {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α]
    (S : Set (Fin k → α)) (a : Fin k → α) : Prop :=
  a ∈ S ∧ ∀ b ∈ S, PrefixDom b a → b = a

/-- Definitional equality for `PaperLib.Order.IsMinimalPrefixDom`. -/
lemma isMinimalPrefixDom_def {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α]
    (S : Set (Fin k → α)) (a : Fin k → α) :
    IsMinimalPrefixDom S a = (a ∈ S ∧ ∀ b ∈ S, PrefixDom b a → b = a) :=
  rfl

/-- Unfolding equivalence for `PaperLib.Order.IsMinimalPrefixDom`. -/
@[grind =]
lemma isMinimalPrefixDom_iff {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α]
    {S : Set (Fin k → α)} {a : Fin k → α} :
    IsMinimalPrefixDom S a ↔ a ∈ S ∧ ∀ b ∈ S, PrefixDom b a → b = a :=
  Iff.rfl

/-- Membership projection from `PaperLib.Order.IsMinimalPrefixDom`. -/
theorem IsMinimalPrefixDom.mem {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α]
    {S : Set (Fin k → α)} {a : Fin k → α} (h : IsMinimalPrefixDom S a) : a ∈ S :=
  h.1

/-- Minimality projection from `PaperLib.Order.IsMinimalPrefixDom`. -/
theorem IsMinimalPrefixDom.eq_of_prefixDom {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α]
    {S : Set (Fin k → α)} {a b : Fin k → α} (ha : IsMinimalPrefixDom S a)
    (hb : b ∈ S) (hba : PrefixDom b a) : b = a :=
  ha.2 b hb hba

/-- The set of `PaperLib.Order.PrefixDom`-minimal elements of any set `S` is an antichain under
`PaperLib.Order.PrefixDom`. -/
theorem isAntichain_isMinimalPrefixDom {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α]
    (S : Set (Fin k → α)) :
    IsAntichain PrefixDom {a | IsMinimalPrefixDom S a} := by
  intro a ha b hb hne hab
  exact hne (hb.2 a ha.1 hab)

private lemma exists_minimal_in_nonempty_finset {k : ℕ} {α : Type*} [AddCommGroup α]
    [PartialOrder α] {T : Finset (Fin k → α)} (hT : T.Nonempty) :
    ∃ m ∈ T, ∀ b ∈ T, PrefixDom b m → b = m := by
  classical
  induction hT using Finset.Nonempty.cons_induction with
  | singleton x =>
    exact ⟨x, Finset.mem_singleton_self x, fun b hb _ ↦ Finset.mem_singleton.mp hb⟩
  | @cons x s hxs _ ih =>
    obtain ⟨m, hm, hmin⟩ := ih
    by_cases hxm : PrefixDom x m
    · refine ⟨x, Finset.mem_cons_self x s, fun b hb hbx ↦ ?_⟩
      rcases Finset.mem_cons.mp hb with rfl | hbs
      · rfl
      · have hbm : PrefixDom b m := prefixDom_trans hbx hxm
        have heq : b = m := hmin b hbs hbm
        subst heq
        exact prefixDom_antisymm hbx hxm
    · refine ⟨m, Finset.mem_cons_of_mem hm, fun b hb hbm ↦ ?_⟩
      rcases Finset.mem_cons.mp hb with rfl | hbs
      · exact False.elim (hxm hbm)
      · exact hmin b hbs hbm

/-- Every element `a` of a finite set `S : Finset (Fin k → α)` is
`PaperLib.Order.PrefixDom`-dominated by some prefix-minimal element `m ∈ S`. -/
theorem exists_isMinimalPrefixDom_le {k : ℕ} {α : Type*} [AddCommGroup α] [PartialOrder α]
    (S : Finset (Fin k → α)) {a : Fin k → α} (ha : a ∈ S) :
    ∃ m ∈ S, IsMinimalPrefixDom (S : Set (Fin k → α)) m ∧ PrefixDom m a := by
  classical
  let T : Finset (Fin k → α) := S.filter (fun b ↦ PrefixDom b a)
  have haT : a ∈ T := Finset.mem_filter.mpr ⟨ha, prefixDom_refl a⟩
  obtain ⟨m, hmT, hmmin⟩ := exists_minimal_in_nonempty_finset ⟨a, haT⟩
  have hmS : m ∈ S := (Finset.mem_filter.mp hmT).1
  have hma : PrefixDom m a := (Finset.mem_filter.mp hmT).2
  refine ⟨m, hmS, ⟨hmS, fun b hb hbm ↦ hmmin b (Finset.mem_filter.mpr ⟨hb, ?_⟩) hbm⟩, hma⟩
  exact prefixDom_trans hbm hma

/-- Computable finset of `PaperLib.Order.PrefixDom`-minimal elements of a finset `S`. -/
@[expose] def minimalPrefixDomFinset {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α]
    [DecidableLE α] [DecidableEq α] (S : Finset (Fin k → α)) : Finset (Fin k → α) :=
  S.filter (fun a ↦ ∀ b ∈ S, PrefixDom b a → b = a)

/-- Definitional equality for `PaperLib.Order.minimalPrefixDomFinset`. -/
lemma minimalPrefixDomFinset_def {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α]
    [DecidableLE α] [DecidableEq α] (S : Finset (Fin k → α)) :
    minimalPrefixDomFinset S = S.filter (fun a ↦ ∀ b ∈ S, PrefixDom b a → b = a) :=
  rfl

/-- Membership in `PaperLib.Order.minimalPrefixDomFinset S` characterizes
`PaperLib.Order.IsMinimalPrefixDom`. -/
@[simp, grind =]
lemma mem_minimalPrefixDomFinset_iff {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α]
    [DecidableLE α] [DecidableEq α] {S : Finset (Fin k → α)} {a : Fin k → α} :
    a ∈ minimalPrefixDomFinset S ↔ IsMinimalPrefixDom (S : Set (Fin k → α)) a := by
  simp only [minimalPrefixDomFinset, Finset.mem_filter, isMinimalPrefixDom_iff, Finset.mem_coe]

/-- `PaperLib.Order.minimalPrefixDomFinset S` is a subset of `S`. -/
theorem minimalPrefixDomFinset_subset {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α]
    [DecidableLE α] [DecidableEq α] (S : Finset (Fin k → α)) :
    minimalPrefixDomFinset S ⊆ S :=
  Finset.filter_subset _ S

/-- `PaperLib.Order.minimalPrefixDomFinset S` forms an antichain under
`PaperLib.Order.PrefixDom`. -/
theorem isAntichain_minimalPrefixDomFinset {k : ℕ} {α : Type*} [AddCommMonoid α] [LE α]
    [DecidableLE α] [DecidableEq α] (S : Finset (Fin k → α)) :
    IsAntichain PrefixDom (minimalPrefixDomFinset S : Set (Fin k → α)) := by
  have hsub : (minimalPrefixDomFinset S : Set (Fin k → α)) ⊆
      {a | IsMinimalPrefixDom (S : Set (Fin k → α)) a} := by
    intro a ha
    exact mem_minimalPrefixDomFinset_iff.mp ha
  exact (isAntichain_isMinimalPrefixDom (S : Set (Fin k → α))).subset hsub

end MinimalElements

section PosStrictAntiAndDuality

/-- The cone of strictly positive, strictly decreasing weight vectors `d : Fin k → ℝ`. -/
@[expose] def IsPosStrictAnti {k : ℕ} (d : Fin k → ℝ) : Prop :=
  StrictAnti d ∧ ∀ i : Fin k, 0 < d i

/-- Definitional equality for `PaperLib.Order.IsPosStrictAnti`. -/
lemma isPosStrictAnti_def {k : ℕ} (d : Fin k → ℝ) :
    IsPosStrictAnti d = (StrictAnti d ∧ ∀ i : Fin k, 0 < d i) :=
  rfl

/-- Unfolding equivalence for `PaperLib.Order.IsPosStrictAnti`. -/
@[grind =]
lemma isPosStrictAnti_iff {k : ℕ} {d : Fin k → ℝ} :
    IsPosStrictAnti d ↔ StrictAnti d ∧ ∀ i : Fin k, 0 < d i :=
  Iff.rfl

/-- Strict antitonicity projection from `PaperLib.Order.IsPosStrictAnti`. -/
theorem IsPosStrictAnti.strictAnti {k : ℕ} {d : Fin k → ℝ} (hd : IsPosStrictAnti d) :
    StrictAnti d :=
  hd.1

/-- Coordinatewise strict positivity projection from `PaperLib.Order.IsPosStrictAnti`. -/
theorem IsPosStrictAnti.pos {k : ℕ} {d : Fin k → ℝ} (hd : IsPosStrictAnti d) (i : Fin k) :
    0 < d i :=
  hd.2 i

private lemma sum_Ici_diff_eq {k : ℕ} (d : Fin k → ℝ) (j : Fin k) :
    ∑ t ∈ Finset.Ici j,
      (if h : t.val + 1 < k then d t - d ⟨t.val + 1, h⟩ else d t) = d j := by
  suffices hgen : ∀ m : ℕ, ∀ j : Fin k, k - 1 - j.val = m →
      ∑ t ∈ Finset.Ici j,
        (if h : t.val + 1 < k then d t - d ⟨t.val + 1, h⟩ else d t) = d j from
    hgen (k - 1 - j.val) j rfl
  intro m
  induction m with
  | zero =>
    intro j hj
    have hnot : ¬ j.val + 1 < k := by omega
    have hset : Finset.Ici j = {j} := by
      ext t
      simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]
      omega
    rw [hset, Finset.sum_singleton]
    simp only [hnot, ↓reduceDIte]
  | succ m ih =>
    intro j hj
    have hlt : j.val + 1 < k := by omega
    let j' : Fin k := ⟨j.val + 1, hlt⟩
    have hnot : j ∉ Finset.Ici j' := by
      simp only [Finset.mem_Ici, Fin.le_def, j']
      omega
    have hset : Finset.Ici j = insert j (Finset.Ici j') := by
      ext t
      simp only [Finset.mem_Ici, Finset.mem_insert, Fin.ext_iff, Fin.le_def, j']
      omega
    rw [hset, Finset.sum_insert hnot]
    simp only [hlt, ↓reduceDIte]
    have hj' : k - 1 - j'.val = m := by simp only [j']; omega
    rw [ih j' hj']
    ring

/-- Abel summation by parts on `Fin k → ℝ`: expresses `∑ i, c i * d i` as the sum over `t`
of the prefix sum `∑ j ∈ Finset.Iic t, c j` multiplied by the forward difference `d t - d (t + 1)`
(and `d (k - 1)` at the final index). -/
theorem sum_mul_eq_prefix_sum_mul_diff {k : ℕ} (c d : Fin k → ℝ) :
    ∑ i : Fin k, c i * d i =
      ∑ t : Fin k, (∑ j ∈ Finset.Iic t, c j) *
        (if h : t.val + 1 < k then d t - d ⟨t.val + 1, h⟩ else d t) := by
  let w : Fin k → ℝ := fun t ↦ if h : t.val + 1 < k then d t - d ⟨t.val + 1, h⟩ else d t
  calc
    ∑ i : Fin k, c i * d i
        = ∑ i : Fin k, c i * ∑ t ∈ Finset.Ici i, w t := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sum_Ici_diff_eq]
    _ = ∑ i : Fin k, ∑ t : Fin k, if i ≤ t then c i * w t else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
    _ = ∑ t : Fin k, ∑ i : Fin k, if i ≤ t then c i * w t else 0 := Finset.sum_comm
    _ = ∑ t : Fin k, (∑ j ∈ Finset.Iic t, c j) * w t := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_mul, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]

/-- Nonempty `Fin (k + 1)` form of Abel summation by parts with explicit `Fin.castSucc`,
`Fin.succ`, and `Fin.last k` terms. -/
theorem sum_mul_eq_prefix_sum_mul_diff_succ {k : ℕ} (c d : Fin (k + 1) → ℝ) :
    ∑ i : Fin (k + 1), c i * d i =
      (∑ t : Fin k, (∑ j ∈ Finset.Iic t.castSucc, c j) * (d t.castSucc - d t.succ)) +
        (∑ j ∈ Finset.Iic (Fin.last k), c j) * d (Fin.last k) := by
  rw [sum_mul_eq_prefix_sum_mul_diff c d, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht : t.castSucc.val + 1 < k + 1 := Nat.succ_lt_succ t.isLt
    simp only [ht, ↓reduceDIte]
    rfl
  · have hlast : ¬ (Fin.last k).val + 1 < k + 1 := by simp
    simp only [hlast, ↓reduceDIte]

private lemma isPosStrictAnti_indicator_perturbation {k : ℕ} (t : Fin k) {ε : ℝ} (hε : 0 < ε) :
    IsPosStrictAnti (fun i : Fin k ↦
      (if i ≤ t then (1 : ℝ) else 0) + ε * ((k - i.val : ℕ) : ℝ)) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have h1 : (if j ≤ t then (1 : ℝ) else 0) ≤ if i ≤ t then 1 else 0 := by
      split_ifs with hjt hit
      · exact le_rfl
      · exact False.elim (hit (le_trans (le_of_lt hij) hjt))
      · exact zero_le_one
      · exact le_rfl
    have hnat : k - j.val < k - i.val := Nat.sub_lt_sub_left i.isLt hij
    have hreal : ((k - j.val : ℕ) : ℝ) < ((k - i.val : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
    nlinarith
  · have h0 : (0 : ℝ) ≤ if i ≤ t then 1 else 0 := by split_ifs <;> norm_num
    have hnat : 0 < k - i.val := Nat.sub_pos_of_lt i.isLt
    have hreal : (0 : ℝ) < ((k - i.val : ℕ) : ℝ) := Nat.cast_pos.mpr hnat
    nlinarith

/-- Duality theorem over `ℝ`: `a` prefix-dominates `b` if and only if every weight vector in
`PaperLib.Order.IsPosStrictAnti` gives `∑ i, a i * d i ≤ ∑ i, b i * d i`. -/
theorem prefixDom_iff_forall_sum_mul_le {k : ℕ} (a b : Fin k → ℝ) :
    PrefixDom a b ↔
      ∀ d : Fin k → ℝ, IsPosStrictAnti d → ∑ i : Fin k, a i * d i ≤ ∑ i : Fin k, b i * d i := by
  constructor
  · -- Step 1: Forward direction via discrete Abel summation by parts.
    intro hab d hd
    have hnonneg : 0 ≤ ∑ i : Fin k, (b i - a i) * d i := by
      rw [sum_mul_eq_prefix_sum_mul_diff (fun i ↦ b i - a i) d]
      refine Finset.sum_nonneg fun t _ ↦ mul_nonneg ?_ ?_
      · simp only [Finset.sum_sub_distrib, sub_nonneg]
        exact hab t
      · by_cases ht : t.val + 1 < k
        · simp only [ht, ↓reduceDIte]
          have hlt : t < ⟨t.val + 1, ht⟩ := Nat.lt_succ_self t.val
          exact sub_nonneg.mpr (le_of_lt (hd.1 hlt))
        · simp only [ht, ↓reduceDIte]
          exact le_of_lt (hd.2 t)
    simp only [sub_mul, Finset.sum_sub_distrib, sub_nonneg] at hnonneg
    exact hnonneg
  · -- Step 2: Converse direction by perturbing the prefix indicator `1_{i ≤ t}`.
    intro h t
    by_contra! hgt
    let S : ℝ := ∑ i ∈ Finset.Iic t, a i - ∑ i ∈ Finset.Iic t, b i
    have hS : 0 < S := sub_pos.mpr hgt
    let C : ℝ := ∑ i : Fin k, (b i - a i) * ((k - i.val : ℕ) : ℝ)
    let ε : ℝ := S / (2 * (|C| + 1))
    have hden : 0 < 2 * (|C| + 1) := by positivity
    have hε : 0 < ε := div_pos hS hden
    let d : Fin k → ℝ :=
      fun i ↦ (if i ≤ t then (1 : ℝ) else 0) + ε * ((k - i.val : ℕ) : ℝ)
    have hd : IsPosStrictAnti d := isPosStrictAnti_indicator_perturbation t hε
    have hineq := h d hd
    -- Step 3: Evaluate the perturbed pairing to contradict `0 ≤ -S + ε * C` with `ε * C ≤ S / 2`.
    have hsplit : ∑ i : Fin k, (b i - a i) * d i =
        (∑ i ∈ Finset.Iic t, b i - ∑ i ∈ Finset.Iic t, a i) + ε * C := by
      have hite : ∑ i : Fin k, (b i - a i) * (if i ≤ t then (1 : ℝ) else 0) =
          ∑ i ∈ Finset.Iic t, b i - ∑ i ∈ Finset.Iic t, a i := by
        have hf : ∀ i : Fin k, (b i - a i) * (if i ≤ t then (1 : ℝ) else 0) =
            if i ≤ t then b i - a i else 0 := fun i ↦ by split_ifs <;> ring
        simp_rw [hf, ← Finset.sum_filter]
        have hIic : Finset.univ.filter (fun i : Fin k ↦ i ≤ t) = Finset.Iic t := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
        rw [hIic, Finset.sum_sub_distrib]
      calc
        ∑ i : Fin k, (b i - a i) * d i
            = ∑ i : Fin k, ((b i - a i) * (if i ≤ t then (1 : ℝ) else 0) +
                ε * ((b i - a i) * ((k - i.val : ℕ) : ℝ))) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [d]
              ring
        _ = (∑ i : Fin k, (b i - a i) * (if i ≤ t then (1 : ℝ) else 0)) +
              ε * ∑ i : Fin k, (b i - a i) * ((k - i.val : ℕ) : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = (∑ i ∈ Finset.Iic t, b i - ∑ i ∈ Finset.Iic t, a i) + ε * C := by
              rw [hite]
    have h0 : 0 ≤ -S + ε * C := by
      have hba : 0 ≤ ∑ i : Fin k, (b i - a i) * d i := by
        simpa only [sub_mul, Finset.sum_sub_distrib, sub_nonneg] using hineq
      linarith [hsplit]
    have hC_bound : ε * C ≤ ε * (|C| + 1) :=
      mul_le_mul_of_nonneg_left ((le_abs_self C).trans (lt_add_one |C|).le) hε.le
    have hhalf : ε * (|C| + 1) = S / 2 := by
      simp only [ε]
      field_simp
    linarith

private lemma prefixDom_intCast_iff {k : ℕ} (a b : Fin k → ℤ) :
    PrefixDom (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) ↔ PrefixDom a b := by
  simp only [prefixDom_iff]
  refine forall_congr' fun t ↦ ?_
  have ha : ∑ i ∈ Finset.Iic t, (a i : ℝ) = ((∑ i ∈ Finset.Iic t, a i : ℤ) : ℝ) := by
    push_cast
    rfl
  have hb : ∑ i ∈ Finset.Iic t, (b i : ℝ) = ((∑ i ∈ Finset.Iic t, b i : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [ha, hb, Int.cast_le]

/-- Duality theorem over `ℤ`: `a` prefix-dominates `b` if and only if every weight vector in
`PaperLib.Order.IsPosStrictAnti` gives `∑ i, (a i : ℝ) * d i ≤ ∑ i, (b i : ℝ) * d i`. -/
theorem prefixDom_int_iff_forall_sum_mul_le {k : ℕ} (a b : Fin k → ℤ) :
    PrefixDom a b ↔
      ∀ d : Fin k → ℝ, IsPosStrictAnti d →
        ∑ i : Fin k, (a i : ℝ) * d i ≤ ∑ i : Fin k, (b i : ℝ) * d i := by
  rw [← prefixDom_intCast_iff]
  exact prefixDom_iff_forall_sum_mul_le (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ))

/-- Minimal-element reduction for strict positivity: for a finite set `S : Finset (Fin k → ℤ)`
and `d` in `PaperLib.Order.IsPosStrictAnti`, `0 < ∑ i, (a i : ℝ) * d i` holds on all of `S` if
and only if it holds on `PaperLib.Order.minimalPrefixDomFinset S`. -/
theorem forall_sum_mul_pos_iff_minimal {k : ℕ} (S : Finset (Fin k → ℤ))
    {d : Fin k → ℝ} (hd : IsPosStrictAnti d) :
    (∀ a ∈ S, 0 < ∑ i : Fin k, (a i : ℝ) * d i) ↔
      (∀ a ∈ minimalPrefixDomFinset S, 0 < ∑ i : Fin k, (a i : ℝ) * d i) := by
  constructor
  · intro h a ha
    exact h a (minimalPrefixDomFinset_subset S ha)
  · intro h a ha
    obtain ⟨m, -, hmmin, hma⟩ := exists_isMinimalPrefixDom_le S ha
    have hm_mem : m ∈ minimalPrefixDomFinset S := mem_minimalPrefixDomFinset_iff.mpr hmmin
    have hpos := h m hm_mem
    have hle := (prefixDom_int_iff_forall_sum_mul_le m a).mp hma d hd
    exact lt_of_lt_of_le hpos hle

end PosStrictAntiAndDuality

section ChainCoverAndL1Chains

/-- General chain-cover upper bound: any finite antichain `A` covered by a finite family of chains
indexed by `s` has cardinality at most `s.card`. -/
theorem card_le_card_of_isChain_cover {β ι : Type*} {r : β → β → Prop}
    {A : Finset β} (hA : IsAntichain r (A : Set β)) {s : Finset ι} {C : ι → Set β}
    (hC : ∀ i ∈ s, IsChain r (C i)) (hcov : ∀ a ∈ A, ∃ i ∈ s, a ∈ C i) :
    A.card ≤ s.card := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  · obtain ⟨i₀, _⟩ := hcov a₀ ha₀
    let f : β → ι := fun a ↦ if ha : a ∈ A then (hcov a ha).choose else i₀
    refine Finset.card_le_card_of_injOn f (fun a ha ↦ ?_) (fun a ha b hb hab ↦ ?_)
    · have ha' : a ∈ A := ha
      simp only [Finset.mem_coe, f, ha', ↓reduceDIte]
      exact (hcov a ha').choose_spec.1
    · have ha' : a ∈ A := ha
      have hb' : b ∈ A := hb
      simp only [f, ha', hb', ↓reduceDIte] at hab
      let ia := (hcov a ha').choose
      have hia : ia ∈ s := (hcov a ha').choose_spec.1
      have haC : a ∈ C ia := (hcov a ha').choose_spec.2
      have hbC : b ∈ C ia := by simpa only [ia, hab] using (hcov b hb').choose_spec.2
      have hsub := inter_subsingleton_of_isAntichain_of_isChain hA (hC ia hia)
      exact hsub ⟨ha', haC⟩ ⟨hb', hbC⟩

/-- Volume bound for the discrete $\ell^1$-ball `Combinatorics.Grid.intL1Ball c n`:
`(Combinatorics.Grid.intL1Ball c n).card ≤ (2 * n + 1) ^ k`. -/
theorem card_intL1Ball_le {k : ℕ} (c : Fin k → ℤ) (n : ℕ) :
    (intL1Ball c n).card ≤ (2 * n + 1) ^ k := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [intLInfBall_def, Fintype.card_piFinset]
  have hprod :
      (∏ i : Fin k, (Finset.Icc (c i - (n : ℤ)) (c i + (n : ℤ))).card) =
        ∏ _i : Fin k, (2 * n + 1) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Int.card_Icc]
    omega
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- First chain on the planar $\ell^1$-sphere of radius `t`: points `a` with
`Combinatorics.Grid.intL1Norm a = t` and either `0 < a 1` or `(a 1 = 0 ∧ a 0 ≤ 0)`. -/
@[expose] def l1SphereChain1 (t : ℕ) : Set (Fin 2 → ℤ) :=
  {a | intL1Norm a = t ∧ (0 < a 1 ∨ (a 1 = 0 ∧ a 0 ≤ 0))}

/-- Definitional equality for `PaperLib.Order.l1SphereChain1`. -/
lemma l1SphereChain1_def (t : ℕ) :
    l1SphereChain1 t =
      {a | intL1Norm a = t ∧ (0 < a 1 ∨ (a 1 = 0 ∧ a 0 ≤ 0))} :=
  rfl

/-- Membership characterization for `PaperLib.Order.l1SphereChain1`. -/
@[grind =]
lemma mem_l1SphereChain1_iff {t : ℕ} {a : Fin 2 → ℤ} :
    a ∈ l1SphereChain1 t ↔
      intL1Norm a = t ∧ (0 < a 1 ∨ (a 1 = 0 ∧ a 0 ≤ 0)) :=
  Iff.rfl

/-- Second chain on the planar $\ell^1$-sphere of radius `t`: points `a` with
`Combinatorics.Grid.intL1Norm a = t` and either `a 1 < 0` or `(a 1 = 0 ∧ 0 < a 0)`. -/
@[expose] def l1SphereChain2 (t : ℕ) : Set (Fin 2 → ℤ) :=
  {a | intL1Norm a = t ∧ (a 1 < 0 ∨ (a 1 = 0 ∧ 0 < a 0))}

/-- Definitional equality for `PaperLib.Order.l1SphereChain2`. -/
lemma l1SphereChain2_def (t : ℕ) :
    l1SphereChain2 t =
      {a | intL1Norm a = t ∧ (a 1 < 0 ∨ (a 1 = 0 ∧ 0 < a 0))} :=
  rfl

/-- Membership characterization for `PaperLib.Order.l1SphereChain2`. -/
@[grind =]
lemma mem_l1SphereChain2_iff {t : ℕ} {a : Fin 2 → ℤ} :
    a ∈ l1SphereChain2 t ↔
      intL1Norm a = t ∧ (a 1 < 0 ∨ (a 1 = 0 ∧ 0 < a 0)) :=
  Iff.rfl

/-- `PaperLib.Order.l1SphereChain1 t` is a chain under `PaperLib.Order.PrefixDom`. -/
theorem isChain_l1SphereChain1 (t : ℕ) : IsChain PrefixDom (l1SphereChain1 t) := by
  intro a ha b hb _
  rw [mem_l1SphereChain1_iff, intL1Norm_def, Fin.sum_univ_two] at ha hb
  rw [prefixDom_fin_two_iff, prefixDom_fin_two_iff]
  omega

/-- `PaperLib.Order.l1SphereChain2 t` is a chain under `PaperLib.Order.PrefixDom`. -/
theorem isChain_l1SphereChain2 (t : ℕ) : IsChain PrefixDom (l1SphereChain2 t) := by
  intro a ha b hb _
  rw [mem_l1SphereChain2_iff, intL1Norm_def, Fin.sum_univ_two] at ha hb
  rw [prefixDom_fin_two_iff, prefixDom_fin_two_iff]
  omega

/-- Inserting `0` into `PaperLib.Order.l1SphereChain1 1` still yields a
`PaperLib.Order.PrefixDom`-chain. -/
theorem isChain_insert_zero_l1SphereChain1_one :
    IsChain PrefixDom (insert (0 : Fin 2 → ℤ) (l1SphereChain1 1)) := by
  refine (isChain_l1SphereChain1 1).insert fun b hb _ ↦ ?_
  rw [mem_l1SphereChain1_iff, intL1Norm_def, Fin.sum_univ_two] at hb
  rw [prefixDom_fin_two_iff, prefixDom_fin_two_iff]
  simp only [Pi.zero_apply, add_zero]
  omega

private lemma mem_l1SphereChain_of_ne_zero {a : Fin 2 → ℤ} (ha : a ≠ 0) :
    let t := intL1Norm a
    1 ≤ t ∧ (a ∈ l1SphereChain1 t ∨ a ∈ l1SphereChain2 t) := by
  intro t
  have hpos : 1 ≤ t := by
    rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero]
    intro hzero
    exact ha (intL1Norm_eq_zero_iff.mp hzero)
  refine ⟨hpos, ?_⟩
  rcases lt_trichotomy (a 1) 0 with hneg | hzero | hpos1
  · exact Or.inr ⟨rfl, Or.inl hneg⟩
  · rcases le_or_gt (a 0) 0 with h0le | h0gt
    · exact Or.inl ⟨rfl, Or.inr ⟨hzero, h0le⟩⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨hzero, h0gt⟩⟩
  · exact Or.inl ⟨rfl, Or.inl hpos1⟩

private lemma card_Icc_one_product_bool (n : ℕ) :
    (Finset.Icc 1 n ×ˢ ({false, true} : Finset Bool)).card = 2 * n := by
  simp only [Finset.card_product, Nat.card_Icc]
  have h2 : ({false, true} : Finset Bool).card = 2 := by decide
  rw [h2]
  omega

/-- Every `PaperLib.Order.PrefixDom`-antichain `A ⊆ (Combinatorics.Grid.intL1Ball 0 n).erase 0`
has cardinality at most `2 * n` (for all `n : ℕ`). -/
theorem card_le_two_mul_of_isAntichain_intL1Ball_erase_zero {n : ℕ}
    {A : Finset (Fin 2 → ℤ)}
    (hsub : A ⊆ (intL1Ball (0 : Fin 2 → ℤ) n).erase 0)
    (hA : IsAntichain PrefixDom (A : Set (Fin 2 → ℤ))) :
    A.card ≤ 2 * n := by
  let s : Finset (ℕ × Bool) := Finset.Icc 1 n ×ˢ ({false, true} : Finset Bool)
  let C : ℕ × Bool → Set (Fin 2 → ℤ) :=
    fun p ↦ if p.2 then l1SphereChain1 p.1 else l1SphereChain2 p.1
  have hcov : ∀ a ∈ A, ∃ p ∈ s, a ∈ C p := by
    intro a ha
    have ha_er := hsub ha
    rw [Finset.mem_erase, mem_intL1Ball, intL1Dist_zero_left] at ha_er
    obtain ⟨hpos, hmem⟩ := mem_l1SphereChain_of_ne_zero ha_er.1
    set t := intL1Norm a
    have ht : t ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hpos, ha_er.2⟩
    rcases hmem with h1 | h2
    · exact ⟨(t, true), Finset.mem_product.mpr ⟨ht, by simp⟩, by simpa [C] using h1⟩
    · exact ⟨(t, false), Finset.mem_product.mpr ⟨ht, by simp⟩, by simpa [C] using h2⟩
  have hC : ∀ p ∈ s, IsChain PrefixDom (C p) := by
    rintro ⟨t, b⟩ _
    cases b <;> simp only [C]
    · exact isChain_l1SphereChain2 t
    · exact isChain_l1SphereChain1 t
  exact (card_le_card_of_isChain_cover hA hC hcov).trans_eq (card_Icc_one_product_bool n)

/-- For `1 ≤ n`, every `PaperLib.Order.PrefixDom`-antichain `A ⊆ Combinatorics.Grid.intL1Ball 0 n`
has cardinality at most `2 * n`. -/
theorem card_le_two_mul_of_isAntichain_intL1Ball {n : ℕ} (hn : 1 ≤ n)
    {A : Finset (Fin 2 → ℤ)} (hsub : A ⊆ intL1Ball (0 : Fin 2 → ℤ) n)
    (hA : IsAntichain PrefixDom (A : Set (Fin 2 → ℤ))) :
    A.card ≤ 2 * n := by
  let s : Finset (ℕ × Bool) := Finset.Icc 1 n ×ˢ ({false, true} : Finset Bool)
  let C : ℕ × Bool → Set (Fin 2 → ℤ) := fun p ↦
    if p.2 then (if p.1 = 1 then insert (0 : Fin 2 → ℤ) (l1SphereChain1 1) else l1SphereChain1 p.1)
    else l1SphereChain2 p.1
  have hcov : ∀ a ∈ A, ∃ p ∈ s, a ∈ C p := by
    intro a ha
    by_cases ha0 : a = 0
    · refine ⟨(1, true), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, by simp⟩, ?_⟩
      simp [C, ha0]
    · have ha_ball : intL1Norm a ≤ n := by
        simpa [mem_intL1Ball, intL1Dist_zero_left] using hsub ha
      obtain ⟨hpos, hmem⟩ := mem_l1SphereChain_of_ne_zero ha0
      set t := intL1Norm a
      have ht : t ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hpos, ha_ball⟩
      rcases hmem with h1 | h2
      · refine ⟨(t, true), Finset.mem_product.mpr ⟨ht, by simp⟩, ?_⟩
        by_cases ht1 : t = 1
        · rw [ht1] at h1
          simp only [C, ht1, ↓reduceIte, h1, Set.mem_insert_iff, or_true]
        · simp only [C, ht1, ↓reduceIte, h1]
      · exact ⟨(t, false), Finset.mem_product.mpr ⟨ht, by simp⟩, by simpa [C] using h2⟩
  have hC : ∀ p ∈ s, IsChain PrefixDom (C p) := by
    rintro ⟨t, b⟩ _
    cases b
    · simp only [C, Bool.false_eq_true, ↓reduceIte]
      exact isChain_l1SphereChain2 t
    · simp only [C, ↓reduceIte]
      split_ifs
      · exact isChain_insert_zero_l1SphereChain1_one
      · exact isChain_l1SphereChain1 t
  exact (card_le_card_of_isChain_cover hA hC hcov).trans_eq (card_Icc_one_product_bool n)

/-- For all `n : ℕ` and any `S ⊆ (Combinatorics.Grid.intL1Ball 0 n).erase 0`, the set of
minimal elements `PaperLib.Order.minimalPrefixDomFinset S` has cardinality at most `2 * n`. -/
theorem card_minimalPrefixDom_subset_intL1Ball_erase_zero_le {n : ℕ}
    {S : Finset (Fin 2 → ℤ)}
    (hsub : S ⊆ (intL1Ball (0 : Fin 2 → ℤ) n).erase 0) :
    (minimalPrefixDomFinset S).card ≤ 2 * n :=
  card_le_two_mul_of_isAntichain_intL1Ball_erase_zero
    ((minimalPrefixDomFinset_subset S).trans hsub) (isAntichain_minimalPrefixDomFinset S)

/-- For `1 ≤ n` and any `S ⊆ Combinatorics.Grid.intL1Ball 0 n`, the set of minimal elements
`PaperLib.Order.minimalPrefixDomFinset S` has cardinality at most `2 * n`. -/
theorem card_minimalPrefixDom_intL1Ball_le {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin 2 → ℤ)} (hsub : S ⊆ intL1Ball (0 : Fin 2 → ℤ) n) :
    (minimalPrefixDomFinset S).card ≤ 2 * n :=
  card_le_two_mul_of_isAntichain_intL1Ball hn
    ((minimalPrefixDomFinset_subset S).trans hsub) (isAntichain_minimalPrefixDomFinset S)

end ChainCoverAndL1Chains

section Examples

/-- Positive example: `![(1 : ℤ), 3]` prefix-dominates `![(2 : ℤ), 2]`. -/
theorem prefixDom_one_three_two_two : PrefixDom (![(1 : ℤ), 3]) (![(2 : ℤ), 2]) := by
  rw [prefixDom_fin_two_iff]
  decide

/-- Negative example: `![(2 : ℤ), 2]` does not prefix-dominate `![(1 : ℤ), 3]`. -/
theorem not_prefixDom_two_two_one_three : ¬ PrefixDom (![(2 : ℤ), 2]) (![(1 : ℤ), 3]) := by
  rw [prefixDom_fin_two_iff]
  decide

/-- Coarseness separation: `PaperLib.Order.PrefixDom` holds between `![(1 : ℤ), 3]` and
`![(2 : ℤ), 2]` on the nontrivial carrier `Fin 2`, whereas pointwise `≤` fails. -/
theorem exists_prefixDom_not_le :
    ∃ (k : ℕ) (a b : Fin k → ℤ), Nontrivial (Fin k) ∧ PrefixDom a b ∧ ¬ (a ≤ b) := by
  refine ⟨2, ![(1 : ℤ), 3], ![(2 : ℤ), 2], inferInstance, prefixDom_one_three_two_two, fun h ↦ ?_⟩
  have h1 : (3 : ℤ) ≤ 2 := h 1
  omega

/-- Positive example for `PaperLib.Order.IsPosStrictAnti`: `![(2 : ℝ), 1]` is strictly decreasing
and strictly positive. -/
theorem isPosStrictAnti_two_one : IsPosStrictAnti (![(2 : ℝ), 1]) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · match i, j with
    | 0, 0 => simp at hij
    | 0, 1 => norm_num
    | 1, 0 => simp at hij
    | 1, 1 => simp at hij
  · match i with
    | 0 => norm_num
    | 1 => norm_num

/-- Negative example for `PaperLib.Order.IsPosStrictAnti`: `![(1 : ℝ), 2]` fails `StrictAnti`. -/
theorem not_isPosStrictAnti_one_two : ¬ IsPosStrictAnti (![(1 : ℝ), 2]) := by
  intro h
  have hlt : (![(1 : ℝ), 2]) 1 < (![(1 : ℝ), 2]) 0 := h.1 (by decide : (0 : Fin 2) < 1)
  norm_num at hlt

/-- Negative example for `PaperLib.Order.IsPosStrictAnti`: `![(1 : ℝ), 0]` fails strict
positivity. -/
theorem not_isPosStrictAnti_one_zero : ¬ IsPosStrictAnti (![(1 : ℝ), 0]) := by
  intro h
  have hpos := h.2 1
  norm_num at hpos

/-- Nontrivial antichain example inside `Combinatorics.Grid.intL1Ball (0 : Fin 2 → ℤ) 2`:
`{![(-1 : ℤ), 1], ![0, -1]}` has cardinality `2` and is a `PaperLib.Order.PrefixDom`-antichain. -/
theorem isAntichain_prefixDom_intL1Ball_two :
    let A : Finset (Fin 2 → ℤ) := {![(-1 : ℤ), 1], ![0, -1]}
    A ⊆ intL1Ball (0 : Fin 2 → ℤ) 2 ∧
      IsAntichain PrefixDom (A : Set (Fin 2 → ℤ)) ∧ A.card = 2 := by
  intro A
  have hsub : A ⊆ intL1Ball (0 : Fin 2 → ℤ) 2 := by
    intro a ha
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
    rw [mem_intL1Ball, intL1Dist_zero_left, intL1Norm_def, Fin.sum_univ_two]
    rcases ha with rfl | rfl <;> decide
  have hanti : IsAntichain PrefixDom (A : Set (Fin 2 → ℤ)) := by
    intro a ha b hb hne hab
    simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rw [prefixDom_fin_two_iff] at hab
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hne rfl
    · revert hab; decide
    · revert hab; decide
    · exact hne rfl
  have hcard : A.card = 2 := by decide
  exact ⟨hsub, hanti, hcard⟩

/-- Sharpness example at `n = 0`: `{0} ⊆ Combinatorics.Grid.intL1Ball 0 0` is a
`PaperLib.Order.PrefixDom`-antichain of cardinality `1 > 2 * 0`, showing sharpness of `1 ≤ n` in
`PaperLib.Order.card_le_two_mul_of_isAntichain_intL1Ball`. -/
theorem isAntichain_intL1Ball_zero_singleton :
    let A : Finset (Fin 2 → ℤ) := {(0 : Fin 2 → ℤ)}
    A ⊆ intL1Ball (0 : Fin 2 → ℤ) 0 ∧
      IsAntichain PrefixDom (A : Set (Fin 2 → ℤ)) ∧ 2 * 0 < A.card := by
  refine ⟨?_, ?_, by simp⟩
  · rw [intL1Ball_zero]
  · simp only [Finset.coe_singleton, IsAntichain.singleton]

/-- Sharpness example for minimal elements at `n = 0`: `(minimalPrefixDomFinset {0}).card = 1 >
2 * 0`. -/
theorem card_minimalPrefixDom_intL1Ball_zero :
    ({(0 : Fin 2 → ℤ)} : Finset (Fin 2 → ℤ)) ⊆ intL1Ball (0 : Fin 2 → ℤ) 0 ∧
      2 * 0 < (minimalPrefixDomFinset ({(0 : Fin 2 → ℤ)} : Finset (Fin 2 → ℤ))).card := by
  refine ⟨by rw [intL1Ball_zero], ?_⟩
  let S : Finset (Fin 2 → ℤ) := {(0 : Fin 2 → ℤ)}
  have hmem :
      (0 : Fin 2 → ℤ) ∈ minimalPrefixDomFinset S := by
    rw [mem_minimalPrefixDomFinset_iff, isMinimalPrefixDom_iff]
    simp only [S, Finset.coe_singleton, Set.mem_singleton_iff, true_and]
    exact fun b hb _ ↦ hb
  have hpos : 0 < (minimalPrefixDomFinset S).card := Finset.card_pos.mpr ⟨0, hmem⟩
  omega

end Examples

end PaperLib.Order
