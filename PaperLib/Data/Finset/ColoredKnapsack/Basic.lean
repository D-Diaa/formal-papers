/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Colored Knapsack Problem: Core Definitions and Combinatorial Foundations

This module defines instances, feasibility, alternating-color orderings, critical colors, and
optimal solutions for the Colored Knapsack Problem ($\mathrm{ColKP}$) under standard Lean axioms.

Given $n$ items with positive integer weights $w_i > 0$, integer profits $p_i \in \mathbb{Z}$, and
colors $\kappa_i \in \{0, \dots, m - 1\}$, together with a positive integer knapsack capacity
$b > 0$, a subset $S \subseteq \{0, \dots, n - 1\}$ is *color-feasible* if its maximum color
multiplicity $d(S) = \max_c |S \cap \mathcal{I}_c|$ satisfies $2 d(S) \le |S| + 1$. Equivalently,
$S$ admits an ordering in which no two consecutive items share the same color. A subset $S$ is
*feasible* if it is both weight-feasible ($w(S) \le b$) and color-feasible.

## Main definitions

* `PaperLib.Optimization.ColoredKnapsack`: an instance of the Colored Knapsack Problem with $n$
  items, $m$ colors, positive integer capacity $b$, positive integer weights $w_i$, integer profits
  $p_i$, and item colors $\kappa_i$.
* `PaperLib.Optimization.ColoredKnapsack.withProfit`,
  `PaperLib.Optimization.ColoredKnapsack.totalWeight`,
  `PaperLib.Optimization.ColoredKnapsack.totalProfit`: profit substitution and additive subset
  weight and profit functionals.
* `PaperLib.Optimization.ColoredKnapsack.colorClass`,
  `PaperLib.Optimization.ColoredKnapsack.colorCount`,
  `PaperLib.Optimization.ColoredKnapsack.maxColorCount`,
  `PaperLib.Optimization.ColoredKnapsack.IsDominantColor`: color classes, color multiplicities,
  maximum color multiplicity, and dominant colors.
* `PaperLib.Optimization.ColoredKnapsack.IsColorFeasible`,
  `PaperLib.Optimization.ColoredKnapsack.IsAlternatingList`,
  `PaperLib.Optimization.ColoredKnapsack.IsFeasible`,
  `PaperLib.Optimization.ColoredKnapsack.IsCriticalColor`: color-feasibility, alternating
  orderings, full feasibility, and critical colors.
* `PaperLib.Optimization.ColoredKnapsack.feasibleSubsets`,
  `PaperLib.Optimization.ColoredKnapsack.opt`, `PaperLib.Optimization.ColoredKnapsack.IsOptimal`,
  `PaperLib.Optimization.ColoredKnapsack.pMax`: finite feasible family, optimal objective value,
  optimal subsets, and maximum item profit.

## Main results

* `PaperLib.Optimization.ColoredKnapsack.isColorFeasible_iff_forall_colorCount`,
  `PaperLib.Optimization.ColoredKnapsack.isColorFeasible_iff_exists_alternating_list`:
  equivalence between $2 d(S) \le |S| + 1$, per-color balance $k_c(S) \le |S \setminus
  \mathcal{I}_c| + 1$, and existence of a duplicate-free alternating-color ordering of $S$.
* `PaperLib.Optimization.ColoredKnapsack.IsCriticalColor.two_mul_colorCount_eq`,
  `PaperLib.Optimization.ColoredKnapsack.IsCriticalColor.unique`: tight count identity and
  uniqueness of critical colors.
* `PaperLib.Optimization.ColoredKnapsack.totalProfit_le_opt`,
  `PaperLib.Optimization.ColoredKnapsack.exists_isOptimal`,
  `PaperLib.Optimization.ColoredKnapsack.profit_le_pMax`,
  `PaperLib.Optimization.ColoredKnapsack.exists_profit_eq_pMax`: existence and attainment of
  optimal subsets and maximum item profits.
* `PaperLib.Optimization.ColoredKnapsack.exists_isOptimal_with_isCriticalColor`,
  `PaperLib.Optimization.ColoredKnapsack.exists_not_isColorFeasible_of_totalWeight_le`:
  non-vacuity of optimal solutions with critical colors and separation from classical capacity
  feasibility.

## References

* [M. Aigner, *Combinatorial theory*][aigner1997] (1997), Classics in Mathematics, Springer-Verlag,
  Berlin, doi:10.1007/978-3-642-59101-3, ISBN 3-540-61787-6, MR1434477.
* [B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors, and Combinatorial
  Probability*][bollobas1986] (1986), Cambridge University Press, ISBN 0521330599.

## Tags

colored knapsack, combinatorial optimization, alternating sequence, color balance, finset
-/

public section

namespace PaperLib

namespace Optimization

open Finset

/-- An instance of the Colored Knapsack Problem ($\mathrm{ColKP}$) with $n$ items and $m$ colors:
each item $i \in \{0, \dots, n - 1\}$ has positive integer weight $w_i > 0$, integer profit
$p_i \in \mathbb{Z}$, and color $\kappa_i \in \{0, \dots, m - 1\}$, subject to positive integer
knapsack capacity $b > 0$. -/
@[ext]
structure ColoredKnapsack (n m : ℕ) where
  /-- Knapsack capacity $b \in \mathbb{Z}_{>0}$. -/
  capacity : ℤ
  /-- Item weights $w_i \in \mathbb{Z}_{>0}$. -/
  weight : Fin n → ℤ
  /-- Item profits $p_i \in \mathbb{Z}$. -/
  profit : Fin n → ℤ
  /-- Item color assignment $\kappa_i \in \{0, \dots, m - 1\}$. -/
  color : Fin n → Fin m
  /-- Positivity of knapsack capacity $b > 0$. -/
  capacity_pos : 0 < capacity
  /-- Positivity of every item weight $w_i > 0$. -/
  weight_pos : ∀ i : Fin n, 0 < weight i

namespace ColoredKnapsack

section ColoredKnapsackAPI

variable {n m : ℕ} (I : ColoredKnapsack n m)

/-! ### Profit Substitution, Total Weight, and Total Profit -/

/-- Replace the profit vector of a `ColoredKnapsack` instance while preserving capacity, weights,
and colors. -/
@[expose]
def withProfit (p' : Fin n → ℤ) : ColoredKnapsack n m where
  capacity := I.capacity
  weight := I.weight
  profit := p'
  color := I.color
  capacity_pos := I.capacity_pos
  weight_pos := I.weight_pos

/-- `withProfit` preserves the knapsack capacity. -/
@[simp]
theorem withProfit_capacity (p' : Fin n → ℤ) : (I.withProfit p').capacity = I.capacity := rfl

/-- `withProfit` preserves item weights. -/
@[simp]
theorem withProfit_weight (p' : Fin n → ℤ) : (I.withProfit p').weight = I.weight := rfl

/-- `withProfit` sets the profit vector to `p'`. -/
@[simp]
theorem withProfit_profit (p' : Fin n → ℤ) : (I.withProfit p').profit = p' := rfl

/-- `withProfit` preserves item colors. -/
@[simp]
theorem withProfit_color (p' : Fin n → ℤ) : (I.withProfit p').color = I.color := rfl

/-- Total weight $w(S) = \sum_{i \in S} w_i$ of a subset $S$ of items. -/
def totalWeight (S : Finset (Fin n)) : ℤ :=
  ∑ i ∈ S, I.weight i

/-- Characterization of `totalWeight` as the finite sum of item weights over `S`. -/
theorem totalWeight_def (S : Finset (Fin n)) :
    I.totalWeight S = ∑ i ∈ S, I.weight i := by
  unfold totalWeight
  rfl

/-- Total weight of the empty item subset is `0`. -/
@[simp]
theorem totalWeight_empty : I.totalWeight ∅ = 0 := by
  simp [totalWeight]

/-- Total weight of a singleton `{i}` equals `I.weight i`. -/
@[simp]
theorem totalWeight_singleton (i : Fin n) : I.totalWeight {i} = I.weight i := by
  simp [totalWeight]

/-- Every item subset has nonnegative total weight. -/
theorem totalWeight_nonneg (S : Finset (Fin n)) : 0 ≤ I.totalWeight S := by
  unfold totalWeight
  exact Finset.sum_nonneg fun i _ ↦ le_of_lt (I.weight_pos i)

/-- Monotonicity of `totalWeight` under subset inclusion. -/
@[gcongr]
theorem totalWeight_mono {S T : Finset (Fin n)} (hST : S ⊆ T) :
    I.totalWeight S ≤ I.totalWeight T := by
  unfold totalWeight
  exact Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ ↦ le_of_lt (I.weight_pos i)

/-- Insertion formula for `totalWeight` when `i ∉ S`. -/
theorem totalWeight_insert {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    I.totalWeight (insert i S) = I.weight i + I.totalWeight S := by
  simp [totalWeight, Finset.sum_insert hi]

/-- Erasure formula for `totalWeight` when `i ∈ S`. -/
theorem totalWeight_erase {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    I.totalWeight (S.erase i) = I.totalWeight S - I.weight i := by
  have h := I.totalWeight_insert (S := S.erase i) (i := i) (Finset.notMem_erase i S)
  rw [Finset.insert_erase hi] at h
  linarith

/-- Total profit $p(S) = \sum_{i \in S} p_i$ of a subset $S$ of items. -/
def totalProfit (S : Finset (Fin n)) : ℤ :=
  ∑ i ∈ S, I.profit i

/-- Characterization of `totalProfit` as the finite sum of item profits over `S`. -/
theorem totalProfit_def (S : Finset (Fin n)) :
    I.totalProfit S = ∑ i ∈ S, I.profit i := by
  unfold totalProfit
  rfl

/-- Total profit of the empty item subset is `0`. -/
@[simp]
theorem totalProfit_empty : I.totalProfit ∅ = 0 := by
  simp [totalProfit]

/-- Total profit of a singleton `{i}` equals `I.profit i`. -/
@[simp]
theorem totalProfit_singleton (i : Fin n) : I.totalProfit {i} = I.profit i := by
  simp [totalProfit]

/-- Substituting profits preserves subset weights. -/
@[simp]
theorem withProfit_totalWeight (p' : Fin n → ℤ) (S : Finset (Fin n)) :
    (I.withProfit p').totalWeight S = I.totalWeight S := by
  unfold totalWeight
  rfl

/-- Total profit under `I.withProfit p'` equals `∑ i ∈ S, p' i`. -/
theorem withProfit_totalProfit (p' : Fin n → ℤ) (S : Finset (Fin n)) :
    (I.withProfit p').totalProfit S = ∑ i ∈ S, p' i := by
  unfold totalProfit
  rfl

/-- Insertion formula for `totalProfit` when `i ∉ S`. -/
theorem totalProfit_insert {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    I.totalProfit (insert i S) = I.profit i + I.totalProfit S := by
  simp [totalProfit, Finset.sum_insert hi]

/-- Erasure formula for `totalProfit` when `i ∈ S`. -/
theorem totalProfit_erase {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    I.totalProfit (S.erase i) = I.totalProfit S - I.profit i := by
  have h := I.totalProfit_insert (S := S.erase i) (i := i) (Finset.notMem_erase i S)
  rw [Finset.insert_erase hi] at h
  linarith

/-! ### Color Classes, Multiplicities, and Dominant Colors -/

/-- Color class $\mathcal{I}_c = \{i \in \mathcal{I} : \kappa_i = c\}$ of all items of color $c$. -/
def colorClass (c : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ I.color i = c

/-- Membership characterization for `colorClass`. -/
@[simp]
theorem mem_colorClass_iff {c : Fin m} {i : Fin n} :
    i ∈ I.colorClass c ↔ I.color i = c := by
  simp [colorClass]

/-- Number $k_c(S) = |S \cap \mathcal{I}_c|$ of items of color $c$ in $S$. -/
def colorCount (S : Finset (Fin n)) (c : Fin m) : ℕ :=
  (S ∩ I.colorClass c).card

/-- Characterization of `colorCount` as `(S ∩ I.colorClass c).card`. -/
theorem colorCount_def (S : Finset (Fin n)) (c : Fin m) :
    I.colorCount S c = (S ∩ I.colorClass c).card := by
  unfold colorCount
  rfl

/-- Expression of `colorCount S c` as the cardinality of `S.filter fun i ↦ I.color i = c`. -/
theorem colorCount_eq_card_filter (S : Finset (Fin n)) (c : Fin m) :
    I.colorCount S c = (S.filter fun i ↦ I.color i = c).card := by
  apply congrArg Finset.card
  ext i
  simp [colorClass]

/-- Every color has multiplicity `0` in the empty subset. -/
@[simp]
theorem colorCount_empty (c : Fin m) : I.colorCount ∅ c = 0 := by
  simp [colorCount]

/-- Color multiplicity is bounded above by subset cardinality. -/
theorem colorCount_le_card (S : Finset (Fin n)) (c : Fin m) :
    I.colorCount S c ≤ S.card :=
  Finset.card_le_card Finset.inter_subset_left

/-- Monotonicity of `colorCount` under subset inclusion. -/
@[gcongr]
theorem colorCount_mono {S T : Finset (Fin n)} (hST : S ⊆ T) (c : Fin m) :
    I.colorCount S c ≤ I.colorCount T c :=
  Finset.card_le_card (Finset.inter_subset_inter_right hST)

/-- Disjoint decomposition of `S.card` into non-`c` and `c`-colored items. -/
theorem card_sdiff_colorClass (S : Finset (Fin n)) (c : Fin m) :
    (S \ I.colorClass c).card + I.colorCount S c = S.card := by
  simp [colorCount, Finset.card_sdiff_add_card_inter]

/-- Sum of color multiplicities over all colors equals `S.card`. -/
theorem sum_colorCount (S : Finset (Fin n)) :
    ∑ c : Fin m, I.colorCount S c = S.card := by
  simp_rw [colorCount_eq_card_filter]
  rw [← Finset.card_biUnion]
  · apply congrArg Finset.card
    ext i
    simp
  · intro c₁ _ c₂ _ hne
    change Disjoint (S.filter fun i ↦ I.color i = c₁) (S.filter fun i ↦ I.color i = c₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter] at hi₁ hi₂
    exact hne (hi₁.2.symm.trans hi₂.2)

/-- Inserting an item `i ∉ S` increments the multiplicity of `I.color i` by `1`. -/
theorem colorCount_insert_of_eq {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    I.colorCount (insert i S) (I.color i) = I.colorCount S (I.color i) + 1 := by
  rw [colorCount_eq_card_filter, colorCount_eq_card_filter, Finset.filter_insert]
  simp [hi]

/-- Inserting an item `i` leaves the multiplicity of any color `c ≠ I.color i` unchanged. -/
theorem colorCount_insert_of_ne {S : Finset (Fin n)} {i : Fin n} {c : Fin m}
    (hc : I.color i ≠ c) :
    I.colorCount (insert i S) c = I.colorCount S c := by
  rw [colorCount_eq_card_filter, colorCount_eq_card_filter, Finset.filter_insert]
  simp [hc]

/-- Erasing an item `i ∈ S` decreases the multiplicity of `I.color i` by `1`. -/
theorem colorCount_erase_of_eq {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    I.colorCount (S.erase i) (I.color i) + 1 = I.colorCount S (I.color i) := by
  have h := I.colorCount_insert_of_eq (S := S.erase i) (i := i) (Finset.notMem_erase i S)
  rw [Finset.insert_erase hi] at h
  exact h.symm

/-- Erasing an item `i` leaves the multiplicity of any color `c ≠ I.color i` unchanged. -/
theorem colorCount_erase_of_ne {S : Finset (Fin n)} {i : Fin n} {c : Fin m}
    (hc : I.color i ≠ c) :
    I.colorCount (S.erase i) c = I.colorCount S c := by
  rw [colorCount_eq_card_filter, colorCount_eq_card_filter, Finset.filter_erase]
  have hi : i ∉ S.filter fun j ↦ I.color j = c := by simp [hc]
  rw [Finset.erase_eq_of_notMem hi]

/-- Maximum color multiplicity $d(S) = \max \{k_c(S) : c \in \mathcal{C}\}$ in $S$. -/
def maxColorCount (S : Finset (Fin n)) : ℕ :=
  Finset.univ.sup fun c ↦ I.colorCount S c

/-- Characterization of `maxColorCount` as the finite supremum of `colorCount S` over `Fin m`. -/
theorem maxColorCount_def (S : Finset (Fin n)) :
    I.maxColorCount S = Finset.univ.sup fun c ↦ I.colorCount S c := by
  unfold maxColorCount
  rfl

/-- Maximum color multiplicity of the empty subset is `0`. -/
@[simp]
theorem maxColorCount_empty : I.maxColorCount ∅ = 0 := by
  simp [maxColorCount]

/-- Each color multiplicity is bounded above by `maxColorCount`. -/
theorem colorCount_le_maxColorCount (S : Finset (Fin n)) (c : Fin m) :
    I.colorCount S c ≤ I.maxColorCount S :=
  Finset.le_sup (Finset.mem_univ c)

/-- Monotonicity of `maxColorCount` under subset inclusion. -/
@[gcongr]
theorem maxColorCount_mono {S T : Finset (Fin n)} (hST : S ⊆ T) :
    I.maxColorCount S ≤ I.maxColorCount T := by
  unfold maxColorCount
  exact Finset.sup_mono_fun fun c _ ↦ I.colorCount_mono hST c

/-- Characterization of upper bounds on `maxColorCount S`. -/
theorem maxColorCount_le_iff {S : Finset (Fin n)} {k : ℕ} :
    I.maxColorCount S ≤ k ↔ ∀ c : Fin m, I.colorCount S c ≤ k := by
  simp [maxColorCount]

/-- Maximum color multiplicity is bounded above by `S.card`. -/
theorem maxColorCount_le_card (S : Finset (Fin n)) :
    I.maxColorCount S ≤ S.card :=
  I.maxColorCount_le_iff.mpr fun c ↦ I.colorCount_le_card S c

/-- Every nonempty subset attains `maxColorCount` at some color. -/
theorem exists_colorCount_eq_maxColorCount_of_nonempty {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∃ c : Fin m, I.colorCount S c = I.maxColorCount S := by
  obtain ⟨i, _⟩ := hS
  have hm : (Finset.univ : Finset (Fin m)).Nonempty := ⟨I.color i, Finset.mem_univ _⟩
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin m)) hm
    (fun c ↦ I.colorCount S c)
  exact ⟨c, hc.symm⟩

/-- A color $c \in \mathcal{C}$ is *dominant* in $S$ if $k_c(S) = d(S)$. -/
def IsDominantColor (S : Finset (Fin n)) (c : Fin m) : Prop :=
  I.colorCount S c = I.maxColorCount S

/-- Characterization of `IsDominantColor` as equality with `maxColorCount`. -/
theorem isDominantColor_iff {S : Finset (Fin n)} {c : Fin m} :
    I.IsDominantColor S c ↔ I.colorCount S c = I.maxColorCount S := by
  unfold IsDominantColor
  rfl

/-- Every nonempty subset admits at least one dominant color. -/
theorem exists_isDominantColor {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∃ c : Fin m, I.IsDominantColor S c :=
  I.exists_colorCount_eq_maxColorCount_of_nonempty hS

/-- Equivalence between `2 * I.maxColorCount S ≤ k` and `∀ c, 2 * I.colorCount S c ≤ k`. -/
theorem two_mul_maxColorCount_le_iff {S : Finset (Fin n)} {k : ℕ} :
    2 * I.maxColorCount S ≤ k ↔ ∀ c : Fin m, 2 * I.colorCount S c ≤ k := by
  constructor
  · intro h c
    have hc := I.colorCount_le_maxColorCount S c
    omega
  · intro h
    rcases eq_empty_or_nonempty S with rfl | hS
    · simp
    · obtain ⟨c, hc⟩ := I.exists_isDominantColor hS
      rw [← hc]
      exact h c

/-! ### Color-Feasibility, Alternating Orderings, and Critical Colors -/

/-- A subset $S \subseteq \mathcal{I}$ is *color-feasible* if $2 d(S) \le |S| + 1$. -/
def IsColorFeasible (S : Finset (Fin n)) : Prop :=
  2 * I.maxColorCount S ≤ S.card + 1

/-- Characterization of `IsColorFeasible` by the inequality `2 * I.maxColorCount S ≤ S.card + 1`. -/
theorem isColorFeasible_iff {S : Finset (Fin n)} :
    I.IsColorFeasible S ↔ 2 * I.maxColorCount S ≤ S.card + 1 := by
  unfold IsColorFeasible
  rfl

/-- Decidability of `IsColorFeasible` via `Nat.decLe`. -/
instance instDecidableIsColorFeasible (S : Finset (Fin n)) :
    Decidable (I.IsColorFeasible S) :=
  decidable_of_iff (2 * I.maxColorCount S ≤ S.card + 1) I.isColorFeasible_iff.symm

/-- The empty subset is color-feasible. -/
@[simp]
theorem isColorFeasible_empty : I.IsColorFeasible ∅ := by
  simp [isColorFeasible_iff]

/-- Every singleton subset is color-feasible. -/
@[simp]
theorem isColorFeasible_singleton (i : Fin n) : I.IsColorFeasible {i} := by
  rw [isColorFeasible_iff, Finset.card_singleton]
  have hle := I.maxColorCount_le_card {i}
  rw [Finset.card_singleton] at hle
  omega

/-- Equivalence between $2 d(S) \le |S| + 1$ and $k_c(S) \le |S \setminus \mathcal{I}_c| + 1$
for every color $c \in \mathcal{C}$. -/
theorem isColorFeasible_iff_forall_colorCount (S : Finset (Fin n)) :
    I.IsColorFeasible S ↔ ∀ c : Fin m, I.colorCount S c ≤ (S \ I.colorClass c).card + 1 := by
  rw [isColorFeasible_iff]
  constructor
  · intro h c
    have hc : I.colorCount S c ≤ I.maxColorCount S := I.colorCount_le_maxColorCount S c
    have hsplit := I.card_sdiff_colorClass S c
    omega
  · intro h
    rcases eq_empty_or_nonempty S with rfl | hS
    · simp
    · obtain ⟨c, hc_dom⟩ := I.exists_isDominantColor hS
      have hc := h c
      have hsplit := I.card_sdiff_colorClass S c
      rw [← hc_dom]
      omega

/-- A list of items has no two consecutive items of the same color. -/
def IsAlternatingList (L : List (Fin n)) : Prop :=
  L.IsChain fun i j ↦ I.color i ≠ I.color j

/-- The empty list is alternating. -/
@[simp]
theorem isAlternatingList_nil : I.IsAlternatingList [] :=
  List.isChain_nil

/-- Every singleton list is alternating. -/
@[simp]
theorem isAlternatingList_singleton (i : Fin n) : I.IsAlternatingList [i] :=
  List.isChain_singleton i

/-- Characterization of `IsAlternatingList` on lists of length at least two. -/
theorem isAlternatingList_cons_cons {a b : Fin n} {L : List (Fin n)} :
    I.IsAlternatingList (a :: b :: L) ↔ I.color a ≠ I.color b ∧ I.IsAlternatingList (b :: L) :=
  List.isChain_cons_cons

/-- The tail of an alternating list is alternating. -/
theorem IsAlternatingList.tail {a : Fin n} {L : List (Fin n)}
    (h : I.IsAlternatingList (a :: L)) : I.IsAlternatingList L :=
  List.isChain_of_isChain_cons h

/-- Characterization of `IsAlternatingList` in terms of adjacent list indices. -/
theorem isAlternatingList_iff_getElem {L : List (Fin n)} :
    I.IsAlternatingList L ↔
      ∀ (k : ℕ) (hk : k + 1 < L.length), I.color L[k] ≠ I.color L[k + 1] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b rest =>
      rw [isAlternatingList_cons_cons, ih]
      constructor
      · rintro ⟨hab, hrest⟩ k hk
        cases k with
        | zero => exact hab
        | succ k' => exact hrest k' (Nat.succ_lt_succ_iff.mp hk)
      · intro h
        refine ⟨h 0 (by simp), fun k' hk' ↦ h (k' + 1) (Nat.succ_lt_succ_iff.mpr hk')⟩

private theorem count_color_le_of_isAlternatingList :
    ∀ (L : List (Fin n)) (c : Fin m), I.IsAlternatingList L →
      2 * (L.filter fun i ↦ decide (I.color i = c)).length ≤ L.length + 1
  | [], _, _ => by simp
  | [a], c, _ => by
      by_cases ha : I.color a = c <;> simp [ha]
  | a :: b :: rest, c, hchain => by
      obtain ⟨hab, htail⟩ := I.isAlternatingList_cons_cons.mp hchain
      have ih := count_color_le_of_isAlternatingList rest c htail.tail
      by_cases ha : I.color a = c
      · have hb : I.color b ≠ c := fun h ↦ hab (ha.trans h.symm)
        simp only [List.filter_cons, ha, hb, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.length_cons]
        omega
      · by_cases hb : I.color b = c
        · simp only [List.filter_cons, ha, hb, decide_true, decide_false, Bool.false_eq_true,
            ↓reduceIte, List.length_cons]
          omega
        · simp only [List.filter_cons, ha, hb, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.length_cons]
          omega

private theorem colorCount_add_le_card {S : Finset (Fin n)} {c₁ c₂ : Fin m} (hne : c₁ ≠ c₂) :
    I.colorCount S c₁ + I.colorCount S c₂ ≤ S.card := by
  have hsum := I.sum_colorCount S
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₁)] at hsum
  have hc₂_mem : c₂ ∈ Finset.univ.erase c₁ :=
    Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ c₂⟩
  rw [← Finset.add_sum_erase _ _ hc₂_mem] at hsum
  omega

private theorem exists_next_color_choice {S : Finset (Fin n)} (hS : S.Nonempty)
    (prev : Option (Fin m)) (hprev : ∀ c₀, prev = some c₀ → 2 * I.colorCount S c₀ ≤ S.card) :
    ∃ c₁ : Fin m, (∀ c₀, prev = some c₀ → c₁ ≠ c₀) ∧
      0 < I.colorCount S c₁ ∧
      ∀ c' : Fin m, (∀ c₀, prev = some c₀ → c' ≠ c₀) →
        I.colorCount S c' ≤ I.colorCount S c₁ := by
  rcases prev with _ | c₀
  · obtain ⟨c₁, hc₁⟩ := I.exists_isDominantColor hS
    have hpos : 0 < I.colorCount S c₁ := by
      by_contra h0
      have hall : ∀ c : Fin m, I.colorCount S c = 0 := by
        intro c
        have hle := I.colorCount_le_maxColorCount S c
        rw [← hc₁] at hle
        omega
      have hsum := I.sum_colorCount S
      have hcard_pos : 0 < S.card := Finset.card_pos.mpr hS
      simp [hall] at hsum
      omega
    refine ⟨c₁, (fun _ h ↦ nomatch h), hpos, fun c' _ ↦ ?_⟩
    rw [hc₁]
    exact I.colorCount_le_maxColorCount S c'
  · have hc₀_le : 2 * I.colorCount S c₀ ≤ S.card := hprev c₀ rfl
    have hrem : (S \ I.colorClass c₀).Nonempty := by
      rw [← Finset.card_pos]
      have hsplit := I.card_sdiff_colorClass S c₀
      have hS_pos : 0 < S.card := Finset.card_pos.mpr hS
      omega
    obtain ⟨y, hy⟩ := hrem
    have hy_ne : I.color y ≠ c₀ := by
      simpa [colorClass] using (Finset.mem_sdiff.mp hy).2
    let C' := Finset.univ.filter fun c : Fin m ↦ c ≠ c₀
    have hC'_ne : C'.Nonempty :=
      ⟨I.color y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ne⟩⟩
    obtain ⟨c₁, hc₁_mem, hc₁_max⟩ :=
      Finset.exists_mem_eq_sup C' hC'_ne (fun c ↦ I.colorCount S c)
    have hc₁_ne : c₁ ≠ c₀ := (Finset.mem_filter.mp hc₁_mem).2
    have hle_y : I.colorCount S (I.color y) ≤ I.colorCount S c₁ := by
      rw [← hc₁_max]
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ne⟩)
    have hy_pos : 0 < I.colorCount S (I.color y) := by
      rw [colorCount_eq_card_filter, Finset.card_pos]
      exact ⟨y, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, rfl⟩⟩
    refine ⟨c₁, fun _ heq ↦ Option.some.inj heq ▸ hc₁_ne, by omega, ?_⟩
    intro c' hc'
    have hc'_ne : c' ≠ c₀ := hc' c₀ rfl
    rw [← hc₁_max]
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'_ne⟩)

private theorem two_mul_maxColorCount_erase_le {S : Finset (Fin n)} {x : Fin n}
    {c₁ : Fin m} {prev : Option (Fin m)} (hxS : x ∈ S) (hxc : I.color x = c₁)
    (hfeas : 2 * I.maxColorCount S ≤ S.card + 1)
    (hprev : ∀ c₀, prev = some c₀ → 2 * I.colorCount S c₀ ≤ S.card)
    (hc₁_max : ∀ c' : Fin m, (∀ c₀, prev = some c₀ → c' ≠ c₀) →
      I.colorCount S c' ≤ I.colorCount S c₁) :
    2 * I.maxColorCount (S.erase x) ≤ (S.erase x).card + 1 := by
  let S' := S.erase x
  change 2 * I.maxColorCount S' ≤ S'.card + 1
  have hS'_card : S'.card + 1 = S.card := Finset.card_erase_add_one hxS
  have hc₁_drop : I.colorCount S' c₁ + 1 = I.colorCount S c₁ := by
    simpa [S', hxc] using I.colorCount_erase_of_eq hxS
  rcases eq_empty_or_nonempty S' with hS'_empty | hS'_ne
  · simp [hS'_empty]
  · obtain ⟨c, hc_dom⟩ := I.exists_isDominantColor hS'_ne
    rw [← hc_dom]
    by_cases hcc₁ : c = c₁
    · subst hcc₁
      have hle : I.colorCount S c ≤ I.maxColorCount S := I.colorCount_le_maxColorCount S c
      omega
    · have hc_eq : I.colorCount S' c = I.colorCount S c := by
        simpa [S'] using I.colorCount_erase_of_ne (S := S) (i := x) (c := c)
          (by rw [hxc]; exact Ne.symm hcc₁)
      have hpair := I.colorCount_add_le_card (S := S) hcc₁
      rcases prev with _ | c₀
      · have hle : I.colorCount S c ≤ I.colorCount S c₁ :=
          hc₁_max c (fun _ h ↦ nomatch h)
        omega
      · by_cases hcc₀ : c = c₀
        · subst hcc₀
          have hc₀_le : 2 * I.colorCount S c ≤ S.card := hprev c rfl
          omega
        · have hle : I.colorCount S c ≤ I.colorCount S c₁ :=
            hc₁_max c (fun _ heq ↦ Option.some.inj heq ▸ hcc₀)
          omega

private theorem exists_alternating_list_aux :
    ∀ (k : ℕ) (S : Finset (Fin n)) (prev : Option (Fin m)),
      S.card = k →
      2 * I.maxColorCount S ≤ S.card + 1 →
      (∀ c₀, prev = some c₀ → 2 * I.colorCount S c₀ ≤ S.card) →
      ∃ L : List (Fin n), L.Nodup ∧ L.toFinset = S ∧ I.IsAlternatingList L ∧
        ∀ c₀, prev = some c₀ → ∀ x ∈ L.head?, I.color x ≠ c₀ := by
  intro k
  induction k with
  | zero =>
    intro S _ hcard _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    exact ⟨[], List.nodup_nil, by simp, I.isAlternatingList_nil, fun _ _ _ h ↦ by simp at h⟩
  | succ k ih =>
    intro S prev hcard hfeas hprev
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    -- Step 1: Select an allowed color `c₁ ≠ prev` maximizing `colorCount S c₁`, and pick `x ∈ S`.
    obtain ⟨c₁, hc₁_prev, hc₁_pos, hc₁_max⟩ := I.exists_next_color_choice hS_ne prev hprev
    obtain ⟨x, hx_mem⟩ := Finset.card_pos.mp hc₁_pos
    have hxS : x ∈ S := (Finset.mem_inter.mp hx_mem).1
    have hxc : I.color x = c₁ := I.mem_colorClass_iff.mp (Finset.mem_inter.mp hx_mem).2
    let S' := S.erase x
    have hS'_card : S'.card = k := by
      rw [Finset.card_erase_of_mem hxS, hcard]
      omega
    have hc₁_drop : I.colorCount S' c₁ + 1 = I.colorCount S c₁ := by
      simpa [S', hxc] using I.colorCount_erase_of_eq hxS
    -- Step 2: Verify the balance and forbidden-head invariants for `S' = S.erase x`.
    have hfeas' : 2 * I.maxColorCount S' ≤ S'.card + 1 :=
      I.two_mul_maxColorCount_erase_le hxS hxc hfeas hprev hc₁_max
    have hprev' : ∀ c₀, some c₁ = some c₀ → 2 * I.colorCount S' c₀ ≤ S'.card := by
      intro c₀ heq
      have hc₀_eq : c₁ = c₀ := Option.some.inj heq
      subst hc₀_eq
      have hle : I.colorCount S c₁ ≤ I.maxColorCount S := I.colorCount_le_maxColorCount S c₁
      omega
    -- Step 3: Apply the induction hypothesis to `S'` and prepend `x`.
    obtain ⟨L', hL'_nodup, hL'_fin, hL'_alt, hL'_head⟩ :=
      ih S' (some c₁) hS'_card hfeas' hprev'
    have hx_not_L' : x ∉ L' := by
      rw [← List.mem_toFinset, hL'_fin]
      simp [S']
    refine ⟨x :: L', List.nodup_cons.mpr ⟨hx_not_L', hL'_nodup⟩, ?_, ?_, ?_⟩
    · rw [List.toFinset_cons, hL'_fin, Finset.insert_erase hxS]
    · rw [IsAlternatingList, List.isChain_cons]
      refine ⟨fun y hy ↦ ?_, hL'_alt⟩
      have hne : I.color y ≠ c₁ := hL'_head c₁ rfl y hy
      rw [hxc]
      exact Ne.symm hne
    · intro c₀ hsome y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      rw [hxc]
      exact hc₁_prev c₀ hsome

/-- Equivalence between $2 d(S) \le |S| + 1$ and the existence of an ordering of $S$ in which no
two consecutive items share the same color. -/
theorem isColorFeasible_iff_exists_alternating_list (S : Finset (Fin n)) :
    I.IsColorFeasible S ↔
      ∃ L : List (Fin n), L.Nodup ∧ L.toFinset = S ∧ I.IsAlternatingList L := by
  constructor
  · intro hfeas
    obtain ⟨L, hnodup, hfin, halt, _⟩ :=
      I.exists_alternating_list_aux S.card S none rfl hfeas (fun _ h ↦ by cases h)
    exact ⟨L, hnodup, hfin, halt⟩
  · rintro ⟨L, hnodup, rfl, halt⟩
    rw [isColorFeasible_iff_forall_colorCount]
    intro c
    have hchain := I.count_color_le_of_isAlternatingList L c halt
    have hcard_all : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnodup
    have hfilt_eq : L.toFinset.filter (fun i ↦ I.color i = c) =
        (L.filter fun i ↦ decide (I.color i = c)).toFinset := by
      ext x
      simp
    have hcard_c : I.colorCount L.toFinset c =
        (L.filter fun i ↦ decide (I.color i = c)).length := by
      rw [colorCount_eq_card_filter, hfilt_eq]
      exact List.toFinset_card_of_nodup (hnodup.filter _)
    have hsplit := I.card_sdiff_colorClass L.toFinset c
    omega

/-- A subset $S \subseteq \mathcal{I}$ is *feasible* for $\mathrm{ColKP}$ if $w(S) \le b$ and
$2 d(S) \le |S| + 1$. -/
def IsFeasible (S : Finset (Fin n)) : Prop :=
  I.totalWeight S ≤ I.capacity ∧ I.IsColorFeasible S

/-- Characterization of `IsFeasible` as weight-feasibility together with color-feasibility. -/
theorem isFeasible_iff {S : Finset (Fin n)} :
    I.IsFeasible S ↔ I.totalWeight S ≤ I.capacity ∧ I.IsColorFeasible S := by
  unfold IsFeasible
  rfl

/-- Decidability of `IsFeasible`. -/
instance instDecidableIsFeasible (S : Finset (Fin n)) : Decidable (I.IsFeasible S) :=
  decidable_of_iff (I.totalWeight S ≤ I.capacity ∧ I.IsColorFeasible S) I.isFeasible_iff.symm

/-- The empty subset is feasible. -/
@[simp]
theorem isFeasible_empty : I.IsFeasible ∅ :=
  ⟨by simp [le_of_lt I.capacity_pos], I.isColorFeasible_empty⟩

/-- A dominant color $c$ is *critical* for $S$ if $k_c(S) = |S \setminus \mathcal{I}_c| + 1$. -/
def IsCriticalColor (S : Finset (Fin n)) (c : Fin m) : Prop :=
  I.IsDominantColor S c ∧ I.colorCount S c = (S \ I.colorClass c).card + 1

/-- Characterization of `IsCriticalColor`. -/
theorem isCriticalColor_iff {S : Finset (Fin n)} {c : Fin m} :
    I.IsCriticalColor S c ↔
      I.IsDominantColor S c ∧ I.colorCount S c = (S \ I.colorClass c).card + 1 := by
  unfold IsCriticalColor
  rfl

/-- A critical color `c` for `S` satisfies `2 * I.colorCount S c = S.card + 1`. -/
theorem IsCriticalColor.two_mul_colorCount_eq {S : Finset (Fin n)} {c : Fin m}
    (hc : I.IsCriticalColor S c) : 2 * I.colorCount S c = S.card + 1 := by
  have hsplit := I.card_sdiff_colorClass S c
  have heq := hc.2
  omega

/-- Any subset admitting a critical color is color-feasible. -/
theorem IsCriticalColor.isColorFeasible {S : Finset (Fin n)} {c : Fin m}
    (hc : I.IsCriticalColor S c) : I.IsColorFeasible S := by
  have hdom : I.colorCount S c = I.maxColorCount S := hc.1
  have htwo := hc.two_mul_colorCount_eq
  rw [isColorFeasible_iff, ← hdom, htwo]

/-- At most one color can be critical for a given subset $S$. -/
theorem IsCriticalColor.unique {S : Finset (Fin n)} {c₁ c₂ : Fin m}
    (h₁ : I.IsCriticalColor S c₁) (h₂ : I.IsCriticalColor S c₂) : c₁ = c₂ := by
  by_contra hne
  have h1 := h₁.two_mul_colorCount_eq
  have h2 := h₂.two_mul_colorCount_eq
  have hpair := I.colorCount_add_le_card (S := S) hne
  omega

/-! ### Optimal Value, Attainment, and Maximum Item Profit -/

/-- The non-empty finite collection of feasible $\mathrm{ColKP}$ subsets. -/
def feasibleSubsets : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter I.IsFeasible

/-- Membership characterization for `feasibleSubsets`. -/
@[simp]
theorem mem_feasibleSubsets_iff {S : Finset (Fin n)} :
    S ∈ I.feasibleSubsets ↔ I.IsFeasible S := by
  simp [feasibleSubsets]

/-- The empty subset belongs to `feasibleSubsets`. -/
theorem empty_mem_feasibleSubsets : ∅ ∈ I.feasibleSubsets :=
  I.mem_feasibleSubsets_iff.mpr I.isFeasible_empty

/-- The family `feasibleSubsets` is always nonempty. -/
theorem feasibleSubsets_nonempty : I.feasibleSubsets.Nonempty :=
  ⟨∅, I.empty_mem_feasibleSubsets⟩

/-- Optimal objective value $\mathrm{OPT} = \max \{p(S) : S \subseteq \mathcal{I},\; w(S) \le b,\;
2 d(S) \le |S| + 1\}$. -/
def opt : ℤ :=
  (I.feasibleSubsets.image I.totalProfit).max' (I.feasibleSubsets_nonempty.image _)

/-- Every feasible subset has total profit at most `I.opt`. -/
theorem totalProfit_le_opt {S : Finset (Fin n)} (hS : I.IsFeasible S) :
    I.totalProfit S ≤ I.opt :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (I.mem_feasibleSubsets_iff.mpr hS))

/-- The optimal objective value is always nonnegative (since `∅` is feasible). -/
theorem zero_le_opt : 0 ≤ I.opt := by
  simpa using I.totalProfit_le_opt I.isFeasible_empty

/-- Upper-bound characterization for `I.opt`. -/
theorem opt_le_iff {k : ℤ} :
    I.opt ≤ k ↔ ∀ S : Finset (Fin n), I.IsFeasible S → I.totalProfit S ≤ k := by
  constructor
  · intro hk S hS
    exact (I.totalProfit_le_opt hS).trans hk
  · intro hk
    unfold opt
    rw [Finset.max'_le_iff]
    intro y hy
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hy
    exact hk S (I.mem_feasibleSubsets_iff.mp hS)

/-- A subset $S \subseteq \mathcal{I}$ is *optimal* if it is feasible and achieves
$p(S) = \mathrm{OPT}$. -/
def IsOptimal (S : Finset (Fin n)) : Prop :=
  I.IsFeasible S ∧ I.totalProfit S = I.opt

/-- Characterization of `IsOptimal`. -/
theorem isOptimal_iff {S : Finset (Fin n)} :
    I.IsOptimal S ↔ I.IsFeasible S ∧ I.totalProfit S = I.opt := by
  unfold IsOptimal
  rfl

/-- An optimal subset achieves `I.opt = I.totalProfit S`. -/
theorem opt_eq_of_isOptimal {S : Finset (Fin n)} (hS : I.IsOptimal S) :
    I.opt = I.totalProfit S :=
  hS.2.symm

/-- Every `ColoredKnapsack` instance admits at least one optimal subset. -/
theorem exists_isOptimal : ∃ S : Finset (Fin n), I.IsOptimal S := by
  have hmem := (I.feasibleSubsets.image I.totalProfit).max'_mem
    (I.feasibleSubsets_nonempty.image _)
  obtain ⟨S, hS_mem, hS_eq⟩ := Finset.mem_image.mp hmem
  exact ⟨S, I.mem_feasibleSubsets_iff.mp hS_mem, hS_eq⟩

/-- Largest item profit $p_{\max} = \max \{p_i : i \in \mathcal{I}\}$ when $n \ge 1$. -/
def pMax [NeZero n] : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty I.profit

/-- Every item profit is bounded above by `I.pMax`. -/
theorem profit_le_pMax [NeZero n] (i : Fin n) : I.profit i ≤ I.pMax :=
  Finset.le_sup' I.profit (Finset.mem_univ i)

/-- Upper-bound characterization for `I.pMax`. -/
theorem pMax_le_iff [NeZero n] {k : ℤ} :
    I.pMax ≤ k ↔ ∀ i : Fin n, I.profit i ≤ k := by
  unfold pMax
  rw [Finset.sup'_le_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- If item `i` maximizes `I.profit`, then `I.pMax = I.profit i`. -/
theorem pMax_eq_of_forall_le [NeZero n] {i : Fin n} (hi : ∀ j : Fin n, I.profit j ≤ I.profit i) :
    I.pMax = I.profit i :=
  le_antisymm (I.pMax_le_iff.mpr hi) (I.profit_le_pMax i)

/-- When $n \ge 1$, some item attains `I.pMax`. -/
theorem exists_profit_eq_pMax [NeZero n] : ∃ i : Fin n, I.profit i = I.pMax := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty I.profit
  exact ⟨i, hi.symm⟩

end ColoredKnapsackAPI

/-! ### Non-Vacuity and Separation Witnesses -/

private def sampleInstance : ColoredKnapsack 3 2 where
  capacity := 5
  weight := fun i ↦ match i with
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 1
  profit := fun i ↦ match i with
    | ⟨0, _⟩ => 4
    | ⟨1, _⟩ => 4
    | ⟨2, _⟩ => 1
  color := fun i ↦ match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
  capacity_pos := by decide
  weight_pos := by decide

/-- Non-vacuity witness: there exists a 3-item, 2-color instance admitting a nonempty optimal
subset with a unique critical color and an alternating-color ordering. -/
theorem exists_isOptimal_with_isCriticalColor :
    ∃ (I : ColoredKnapsack 3 2) (S : Finset (Fin 3)) (c : Fin 2) (L : List (Fin 3)),
      S.Nonempty ∧ I.IsOptimal S ∧ I.IsCriticalColor S c ∧
        L.Nodup ∧ L.toFinset = S ∧ I.IsAlternatingList L := by
  have hcount0 : sampleInstance.colorCount {0, 1, 2} 0 = 2 := by
    rw [colorCount_eq_card_filter]
    decide
  have hcount1 : sampleInstance.colorCount {0, 1, 2} 1 = 1 := by
    rw [colorCount_eq_card_filter]
    decide
  have hmax_le : sampleInstance.maxColorCount {0, 1, 2} ≤ 2 := by
    rw [maxColorCount_le_iff]
    intro c
    match c with
    | 0 => omega
    | 1 => omega
  have hmax_ge : 2 ≤ sampleInstance.maxColorCount {0, 1, 2} := by
    have hle := sampleInstance.colorCount_le_maxColorCount {0, 1, 2} 0
    omega
  have hmax : sampleInstance.maxColorCount {0, 1, 2} = 2 := by omega
  have hfeas : sampleInstance.IsFeasible {0, 1, 2} := by
    rw [isFeasible_iff, totalWeight_def, isColorFeasible_iff, hmax]
    refine ⟨by decide, ?_⟩
    have hcard : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
    omega
  have hprof : sampleInstance.totalProfit {0, 1, 2} = 9 := by
    rw [totalProfit_def]
    decide
  have hprof_nonneg : ∀ i : Fin 3, 0 ≤ sampleInstance.profit i := by decide
  have hopt_le : sampleInstance.opt ≤ 9 := by
    rw [opt_le_iff]
    intro S _
    rw [totalProfit_def]
    have hsub : ∑ i ∈ S, sampleInstance.profit i ≤ ∑ i : Fin 3, sampleInstance.profit i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦ hprof_nonneg i
    have htot : ∑ i : Fin 3, sampleInstance.profit i = 9 := by decide
    omega
  have hopt_ge : 9 ≤ sampleInstance.opt := by
    have hle := sampleInstance.totalProfit_le_opt hfeas
    omega
  have hcrit : sampleInstance.IsCriticalColor {0, 1, 2} 0 := by
    rw [isCriticalColor_iff, isDominantColor_iff, hcount0, hmax]
    refine ⟨rfl, ?_⟩
    have hsdiff : ({0, 1, 2} \ sampleInstance.colorClass 0).card = 1 := by
      have hcard : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
      have hsplit := sampleInstance.card_sdiff_colorClass {0, 1, 2} 0
      omega
    omega
  refine ⟨sampleInstance, {0, 1, 2}, 0, [0, 2, 1], by decide, ⟨hfeas, by omega⟩, hcrit,
    by decide, by decide, ?_⟩
  simp [IsAlternatingList, sampleInstance]

/-- Separation witness: the color-balance constraint strictly refines classical capacity
feasibility, as there exists a weight-feasible subset that is not color-feasible. -/
theorem exists_not_isColorFeasible_of_totalWeight_le :
    ∃ (I : ColoredKnapsack 3 2) (S : Finset (Fin 3)),
      S.Nonempty ∧ I.totalWeight S ≤ I.capacity ∧ ¬ I.IsColorFeasible S := by
  refine ⟨sampleInstance, {0, 1}, by decide, ?_, ?_⟩
  · rw [totalWeight_def]
    decide
  · intro h
    have hcount0 : sampleInstance.colorCount {0, 1} 0 = 2 := by
      rw [colorCount_eq_card_filter]
      decide
    have h1 : 2 ≤ sampleInstance.maxColorCount {0, 1} := by
      have hle := sampleInstance.colorCount_le_maxColorCount {0, 1} 0
      omega
    have h2 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    rw [isColorFeasible_iff, h2] at h
    omega

end ColoredKnapsack

end Optimization

end PaperLib
