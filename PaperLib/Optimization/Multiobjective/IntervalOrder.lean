/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed Bounded Intervals, Interval Arithmetic, and Lower-Upper Pareto Orders

Closed bounded intervals $\mathcal{K}_c = \{[a^L, a^U] : a^L \le a^U\}$, interval arithmetic
operations (addition, subtraction, scalar multiplication, and interval division away from zero),
lower-upper ($LU$) interval order relations ($\le_{LU}$, $<_{LU}$, $<^s_{LU}$), and four
$LU$-Pareto efficiency notions for interval-valued multiobjective optimization:

1. **Closed intervals and interval arithmetic**: `Multiobjective.ClosedInterval`,
   `ClosedInterval.add`, `ClosedInterval.sub`, `ClosedInterval.smul`, `ClosedInterval.div`, and the
   explicit nonneg-numerator / positive-denominator formula `ClosedInterval.div_of_nonneg_of_pos`.
2. **Lower-upper interval order relations**: `ClosedInterval.leLU`, `ClosedInterval.ltLU` (with
   its three-case endpoint characterization `ClosedInterval.ltLU_iff_cases`), and
   `ClosedInterval.strictLtLU`.
3. **Interval-valued multiobjective Pareto efficiency**: `Multiobjective.IntervalVecLeLU`,
   `Multiobjective.IntervalVecStrictLtLU`, `Multiobjective.IsType1Pareto`,
   `Multiobjective.IsType2Pareto`, `Multiobjective.IsType1WeaklyPareto`, and
   `Multiobjective.IsType2WeaklyPareto`, together with their inclusion hierarchy and endpoint-pair
   reductions to `Multiobjective.IsEfficient` and `Multiobjective.IsWeaklyEfficient`.

## Main declarations

- `Multiobjective.ClosedInterval`, `Multiobjective.ClosedInterval.div`,
  `Multiobjective.ClosedInterval.div_of_nonneg_of_pos`.
- `Multiobjective.ClosedInterval.leLU`, `Multiobjective.ClosedInterval.ltLU`,
  `Multiobjective.ClosedInterval.ltLU_iff_cases`, `Multiobjective.ClosedInterval.strictLtLU`.
- `Multiobjective.IntervalVecLeLU`, `Multiobjective.IntervalVecStrictLtLU`,
  `Multiobjective.IsType1Pareto`, `Multiobjective.IsType2Pareto`,
  `Multiobjective.IsType1WeaklyPareto`, `Multiobjective.IsType2WeaklyPareto`.
- `Multiobjective.IsType1Pareto.isType2Pareto`,
  `Multiobjective.IsType2Pareto.isType2WeaklyPareto`,
  `Multiobjective.IsType1Pareto.isType1WeaklyPareto`,
  `Multiobjective.IsType1WeaklyPareto.isType2WeaklyPareto`.
- `Multiobjective.isType1Pareto_iff_isEfficient_endpointObj`,
  `Multiobjective.isType2WeaklyPareto_iff_isWeaklyEfficient_endpointObj`.
-/

@[expose] public section

namespace Multiobjective

section ClosedIntervalDef

/-- A closed bounded interval $[a^L, a^U]$ in an ordered type $\alpha$ with $a^L \le a^U$. -/
@[ext]
structure ClosedInterval (α : Type*) [LE α] where
  /-- Lower endpoint $a^L$. -/
  lower : α
  /-- Upper endpoint $a^U$. -/
  upper : α
  /-- Endpoint ordering $a^L \le a^U$. -/
  lower_le_upper : lower ≤ upper

/-- Degenerate point interval $[a, a]$. -/
def ClosedInterval.singleton {α : Type*} [Preorder α] (a : α) : ClosedInterval α where
  lower := a
  upper := a
  lower_le_upper := le_rfl

@[simp, grind =]
theorem ClosedInterval.singleton_lower {α : Type*} [Preorder α] (a : α) :
    (ClosedInterval.singleton a).lower = a := rfl

@[simp, grind =]
theorem ClosedInterval.singleton_upper {α : Type*} [Preorder α] (a : α) :
    (ClosedInterval.singleton a).upper = a := rfl

end ClosedIntervalDef

section IntervalArithmetic

/-- Minkowski sum $[a^L, a^U] + [b^L, b^U] = [a^L + b^L, a^U + b^U]$ of closed real intervals. -/
def ClosedInterval.add (a b : ClosedInterval ℝ) : ClosedInterval ℝ where
  lower := a.lower + b.lower
  upper := a.upper + b.upper
  lower_le_upper := add_le_add a.lower_le_upper b.lower_le_upper

instance : Add (ClosedInterval ℝ) where
  add := ClosedInterval.add

theorem ClosedInterval.add_def (a b : ClosedInterval ℝ) :
    a + b = ClosedInterval.add a b := rfl

@[simp, grind =]
theorem ClosedInterval.add_lower (a b : ClosedInterval ℝ) :
    (a + b).lower = a.lower + b.lower := rfl

@[simp, grind =]
theorem ClosedInterval.add_upper (a b : ClosedInterval ℝ) :
    (a + b).upper = a.upper + b.upper := rfl

/-- Minkowski difference $[a^L, a^U] - [b^L, b^U] = [a^L - b^U, a^U - b^L]$ of closed real
intervals. -/
def ClosedInterval.sub (a b : ClosedInterval ℝ) : ClosedInterval ℝ where
  lower := a.lower - b.upper
  upper := a.upper - b.lower
  lower_le_upper := sub_le_sub a.lower_le_upper b.lower_le_upper

instance : Sub (ClosedInterval ℝ) where
  sub := ClosedInterval.sub

theorem ClosedInterval.sub_def (a b : ClosedInterval ℝ) :
    a - b = ClosedInterval.sub a b := rfl

@[simp, grind =]
theorem ClosedInterval.sub_lower (a b : ClosedInterval ℝ) :
    (a - b).lower = a.lower - b.upper := rfl

@[simp, grind =]
theorem ClosedInterval.sub_upper (a b : ClosedInterval ℝ) :
    (a - b).upper = a.upper - b.lower := rfl

/-- Real scalar multiplication $k [a^L, a^U]$ on closed real intervals. -/
noncomputable def ClosedInterval.smul (k : ℝ) (a : ClosedInterval ℝ) : ClosedInterval ℝ where
  lower := if 0 ≤ k then k * a.lower else k * a.upper
  upper := if 0 ≤ k then k * a.upper else k * a.lower
  lower_le_upper := by
    split_ifs with hk
    · exact mul_le_mul_of_nonneg_left a.lower_le_upper hk
    · exact mul_le_mul_of_nonpos_left a.lower_le_upper (le_of_not_ge hk)

noncomputable instance : SMul ℝ (ClosedInterval ℝ) where
  smul := ClosedInterval.smul

theorem ClosedInterval.smul_def (k : ℝ) (a : ClosedInterval ℝ) :
    k • a = ClosedInterval.smul k a := rfl

@[simp]
theorem ClosedInterval.smul_lower_of_nonneg {k : ℝ} (hk : 0 ≤ k) (a : ClosedInterval ℝ) :
    (k • a).lower = k * a.lower := by
  change (if 0 ≤ k then k * a.lower else k * a.upper) = k * a.lower
  exact ite_eq_left_iff.mpr fun h ↦ absurd hk h

@[simp]
theorem ClosedInterval.smul_upper_of_nonneg {k : ℝ} (hk : 0 ≤ k) (a : ClosedInterval ℝ) :
    (k • a).upper = k * a.upper := by
  change (if 0 ≤ k then k * a.upper else k * a.lower) = k * a.upper
  exact ite_eq_left_iff.mpr fun h ↦ absurd hk h

@[simp]
theorem ClosedInterval.smul_lower_of_neg {k : ℝ} (hk : k < 0) (a : ClosedInterval ℝ) :
    (k • a).lower = k * a.upper := by
  change (if 0 ≤ k then k * a.lower else k * a.upper) = k * a.upper
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hk)

@[simp]
theorem ClosedInterval.smul_upper_of_neg {k : ℝ} (hk : k < 0) (a : ClosedInterval ℝ) :
    (k • a).upper = k * a.lower := by
  change (if 0 ≤ k then k * a.upper else k * a.lower) = k * a.lower
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hk)

/-- Interval quotient $A / B$ for $0 \notin [b^L, b^U]$, defined by endpoint extrema
$[\min(a^L/b^L, a^L/b^U, a^U/b^L, a^U/b^U), \max(a^L/b^L, a^L/b^U, a^U/b^L, a^U/b^U)]$. -/
noncomputable def ClosedInterval.div (a b : ClosedInterval ℝ) : ClosedInterval ℝ where
  lower := min (min (a.lower / b.lower) (a.lower / b.upper))
    (min (a.upper / b.lower) (a.upper / b.upper))
  upper := max (max (a.lower / b.lower) (a.lower / b.upper))
    (max (a.upper / b.lower) (a.upper / b.upper))
  lower_le_upper :=
    (min_le_left _ _).trans ((min_le_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))

/-- Definitional unfolding of `ClosedInterval.div`. -/
theorem ClosedInterval.div_def (a b : ClosedInterval ℝ) :
    a.div b =
      { lower := min (min (a.lower / b.lower) (a.lower / b.upper))
          (min (a.upper / b.lower) (a.upper / b.upper))
        upper := max (max (a.lower / b.lower) (a.lower / b.upper))
          (max (a.upper / b.lower) (a.upper / b.upper))
        lower_le_upper := (min_le_left _ _).trans
          ((min_le_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) } := rfl

/-- When $0 \le a^L \le a^U$ and $0 < b^L \le b^U$, interval division simplifies to
$[a^L / b^U, a^U / b^L]$. -/
theorem ClosedInterval.div_of_nonneg_of_pos {a b : ClosedInterval ℝ}
    (ha : 0 ≤ a.lower) (hb : 0 < b.lower) :
    a.div b =
      { lower := a.lower / b.upper
        upper := a.upper / b.lower
        lower_le_upper := div_le_div₀ (ha.trans a.lower_le_upper) a.lower_le_upper hb
          b.lower_le_upper } := by
  have hbU : 0 < b.upper := hb.trans_le b.lower_le_upper
  have haU : 0 ≤ a.upper := ha.trans a.lower_le_upper
  have h1 : a.lower / b.upper ≤ a.lower / b.lower :=
    div_le_div_of_nonneg_left ha hb b.lower_le_upper
  have h2 : a.lower / b.upper ≤ a.upper / b.upper :=
    div_le_div_of_nonneg_right a.lower_le_upper hbU.le
  have h3 : a.lower / b.upper ≤ a.upper / b.lower := h1.trans
    (div_le_div_of_nonneg_right a.lower_le_upper hb.le)
  have h4 : a.upper / b.upper ≤ a.upper / b.lower :=
    div_le_div_of_nonneg_left haU hb b.lower_le_upper
  have h5 : a.lower / b.lower ≤ a.upper / b.lower :=
    div_le_div_of_nonneg_right a.lower_le_upper hb.le
  ext <;> dsimp [ClosedInterval.div]
  · apply le_antisymm
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact le_min (le_min h1 le_rfl) (le_min h3 h2)
  · apply le_antisymm
    · exact max_le (max_le h5 (h2.trans h4)) (max_le le_rfl h4)
    · exact (le_max_left _ _).trans (le_max_right _ _)

end IntervalArithmetic

section LowerUpperOrder

/-- Lower-upper weak interval order $A \le_{LU} B \iff a^L \le b^L \land a^U \le b^U$. -/
def ClosedInterval.leLU {α : Type*} [LE α] (a b : ClosedInterval α) : Prop :=
  a.lower ≤ b.lower ∧ a.upper ≤ b.upper

/-- Definitional unfolding of `ClosedInterval.leLU`. -/
theorem ClosedInterval.leLU_def {α : Type*} [LE α] (a b : ClosedInterval α) :
    a.leLU b = (a.lower ≤ b.lower ∧ a.upper ≤ b.upper) := rfl

/-- Membership/logical characterization of `ClosedInterval.leLU`. -/
@[simp, grind =]
theorem ClosedInterval.leLU_iff {α : Type*} [LE α] {a b : ClosedInterval α} :
    a.leLU b ↔ a.lower ≤ b.lower ∧ a.upper ≤ b.upper := Iff.rfl

theorem ClosedInterval.leLU_refl {α : Type*} [Preorder α] (a : ClosedInterval α) :
    a.leLU a := ⟨le_rfl, le_rfl⟩

theorem ClosedInterval.leLU_trans {α : Type*} [Preorder α] {a b c : ClosedInterval α}
    (hab : a.leLU b) (hbc : b.leLU c) : a.leLU c :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

theorem ClosedInterval.leLU_antisymm {α : Type*} [PartialOrder α] {a b : ClosedInterval α}
    (hab : a.leLU b) (hba : b.leLU a) : a = b :=
  ClosedInterval.ext (le_antisymm hab.1 hba.1) (le_antisymm hab.2 hba.2)

/-- Lower-upper strict interval order $A <_{LU} B \iff A \le_{LU} B \land A \ne B$. -/
def ClosedInterval.ltLU {α : Type*} [PartialOrder α] (a b : ClosedInterval α) : Prop :=
  a.leLU b ∧ a ≠ b

/-- Definitional unfolding of `ClosedInterval.ltLU`. -/
theorem ClosedInterval.ltLU_def {α : Type*} [PartialOrder α] (a b : ClosedInterval α) :
    a.ltLU b = (a.leLU b ∧ a ≠ b) := rfl

/-- Logical characterization of `ClosedInterval.ltLU`. -/
@[simp, grind =]
theorem ClosedInterval.ltLU_iff {α : Type*} [PartialOrder α] {a b : ClosedInterval α} :
    a.ltLU b ↔ a.leLU b ∧ a ≠ b := Iff.rfl

/-- Three-case endpoint characterization of $A <_{LU} B$: either $a^L < b^L \land a^U \le b^U$, or
$a^L \le b^L \land a^U < b^U$ (equivalently covering $a^L < b^L \land a^U < b^U$). -/
theorem ClosedInterval.ltLU_iff_cases {α : Type*} [PartialOrder α] {a b : ClosedInterval α} :
    a.ltLU b ↔
      (a.lower < b.lower ∧ a.upper ≤ b.upper) ∨ (a.lower ≤ b.lower ∧ a.upper < b.upper) := by
  rw [ClosedInterval.ltLU_iff, ClosedInterval.leLU_iff]
  constructor
  · rintro ⟨⟨hL, hU⟩, hne⟩
    rcases eq_or_lt_of_le hL with hLeq | hLlt
    · right
      refine ⟨hL, lt_of_le_of_ne hU fun hUeq ↦ hne (ClosedInterval.ext hLeq hUeq)⟩
    · exact Or.inl ⟨hLlt, hU⟩
  · rintro (⟨hL, hU⟩ | ⟨hL, hU⟩)
    · exact ⟨⟨hL.le, hU⟩, fun h ↦ hL.ne (congrArg ClosedInterval.lower h)⟩
    · exact ⟨⟨hL, hU.le⟩, fun h ↦ hU.ne (congrArg ClosedInterval.upper h)⟩

/-- Lower-upper strongly strict interval order $A <^s_{LU} B \iff a^L < b^L \land a^U < b^U$. -/
def ClosedInterval.strictLtLU {α : Type*} [Preorder α] (a b : ClosedInterval α) : Prop :=
  a.lower < b.lower ∧ a.upper < b.upper

/-- Definitional unfolding of `ClosedInterval.strictLtLU`. -/
theorem ClosedInterval.strictLtLU_def {α : Type*} [Preorder α] (a b : ClosedInterval α) :
    a.strictLtLU b = (a.lower < b.lower ∧ a.upper < b.upper) := rfl

/-- Logical characterization of `ClosedInterval.strictLtLU`. -/
@[simp, grind =]
theorem ClosedInterval.strictLtLU_iff {α : Type*} [Preorder α] {a b : ClosedInterval α} :
    a.strictLtLU b ↔ a.lower < b.lower ∧ a.upper < b.upper := Iff.rfl

theorem ClosedInterval.StrictLtLU.ltLU {α : Type*} [PartialOrder α] {a b : ClosedInterval α}
    (h : a.strictLtLU b) : a.ltLU b :=
  ClosedInterval.ltLU_iff_cases.2 (Or.inl ⟨h.1, h.2.le⟩)

end LowerUpperOrder

section VectorPareto

/-- Componentwise $LU$-dominance $\mathcal{A} \preceq_{LU} \mathcal{B}$ on interval vectors:
$A_i \le_{LU} B_i$ for all $i$ and $A_k <_{LU} B_k$ for at least one $k$. -/
def IntervalVecLeLU {ι α : Type*} [PartialOrder α] (A B : ι → ClosedInterval α) : Prop :=
  (∀ i, (A i).leLU (B i)) ∧ ∃ k, (A k).ltLU (B k)

/-- Definitional unfolding of `Multiobjective.IntervalVecLeLU`. -/
theorem intervalVecLeLU_def {ι α : Type*} [PartialOrder α] (A B : ι → ClosedInterval α) :
    IntervalVecLeLU A B = ((∀ i, (A i).leLU (B i)) ∧ ∃ k, (A k).ltLU (B k)) := rfl

/-- Logical characterization of `Multiobjective.IntervalVecLeLU`. -/
@[simp, grind =]
theorem intervalVecLeLU_iff {ι α : Type*} [PartialOrder α] {A B : ι → ClosedInterval α} :
    IntervalVecLeLU A B ↔ (∀ i, (A i).leLU (B i)) ∧ ∃ k, (A k).ltLU (B k) := Iff.rfl

/-- Componentwise strictly strong $LU$-dominance $\mathcal{A} \prec^s_{LU} \mathcal{B}$:
$A_i <^s_{LU} B_i$ for all $i$. -/
def IntervalVecStrictLtLU {ι α : Type*} [Preorder α] (A B : ι → ClosedInterval α) : Prop :=
  ∀ i, (A i).strictLtLU (B i)

/-- Definitional unfolding of `Multiobjective.IntervalVecStrictLtLU`. -/
theorem intervalVecStrictLtLU_def {ι α : Type*} [Preorder α] (A B : ι → ClosedInterval α) :
    IntervalVecStrictLtLU A B = ∀ i, (A i).strictLtLU (B i) := rfl

/-- Logical characterization of `Multiobjective.IntervalVecStrictLtLU`. -/
@[simp, grind =]
theorem intervalVecStrictLtLU_iff {ι α : Type*} [Preorder α] {A B : ι → ClosedInterval α} :
    IntervalVecStrictLtLU A B ↔ ∀ i, (A i).strictLtLU (B i) := Iff.rfl

/-- Type-1 $LU$-Pareto optimality on $S$: $\bar x \in S$ and no $x \in S$ satisfies
$F(x) \preceq_{LU} F(\bar x)$. -/
def IsType1Pareto {U ι α : Type*} [PartialOrder α]
    (S : Set U) (F : U → ι → ClosedInterval α) (xBar : U) : Prop :=
  xBar ∈ S ∧ ∀ x ∈ S, ¬ IntervalVecLeLU (F x) (F xBar)

/-- Definitional unfolding of `Multiobjective.IsType1Pareto`. -/
theorem isType1Pareto_def {U ι α : Type*} [PartialOrder α]
    (S : Set U) (F : U → ι → ClosedInterval α) (xBar : U) :
    IsType1Pareto S F xBar = (xBar ∈ S ∧ ∀ x ∈ S, ¬ IntervalVecLeLU (F x) (F xBar)) := rfl

/-- Logical characterization of `Multiobjective.IsType1Pareto`. -/
@[simp, grind =]
theorem isType1Pareto_iff {U ι α : Type*} [PartialOrder α]
    {S : Set U} {F : U → ι → ClosedInterval α} {xBar : U} :
    IsType1Pareto S F xBar ↔ xBar ∈ S ∧ ∀ x ∈ S, ¬ IntervalVecLeLU (F x) (F xBar) := Iff.rfl

/-- Type-2 $LU$-Pareto optimality on $S$: $\bar x \in S$ and no $x \in S$ has
$F_i(x) \le_{LU} F_i(\bar x)$ for all $i$ and $F_k(x) <^s_{LU} F_k(\bar x)$ for some $k$. -/
def IsType2Pareto {U ι α : Type*} [PartialOrder α]
    (S : Set U) (F : U → ι → ClosedInterval α) (xBar : U) : Prop :=
  xBar ∈ S ∧ ∀ x ∈ S, ¬ ((∀ i, (F x i).leLU (F xBar i)) ∧ ∃ k, (F x k).strictLtLU (F xBar k))

/-- Definitional unfolding of `Multiobjective.IsType2Pareto`. -/
theorem isType2Pareto_def {U ι α : Type*} [PartialOrder α]
    (S : Set U) (F : U → ι → ClosedInterval α) (xBar : U) :
    IsType2Pareto S F xBar =
      (xBar ∈ S ∧ ∀ x ∈ S,
        ¬ ((∀ i, (F x i).leLU (F xBar i)) ∧ ∃ k, (F x k).strictLtLU (F xBar k))) := rfl

/-- Logical characterization of `Multiobjective.IsType2Pareto`. -/
@[simp, grind =]
theorem isType2Pareto_iff {U ι α : Type*} [PartialOrder α]
    {S : Set U} {F : U → ι → ClosedInterval α} {xBar : U} :
    IsType2Pareto S F xBar ↔
      xBar ∈ S ∧ ∀ x ∈ S,
        ¬ ((∀ i, (F x i).leLU (F xBar i)) ∧ ∃ k, (F x k).strictLtLU (F xBar k)) := Iff.rfl

/-- Type-1 weakly $LU$-Pareto optimality on $S$: $\bar x \in S$ and no $x \in S$ has
$F_i(x) <_{LU} F_i(\bar x)$ for all $i$. -/
def IsType1WeaklyPareto {U ι α : Type*} [PartialOrder α]
    (S : Set U) (F : U → ι → ClosedInterval α) (xBar : U) : Prop :=
  xBar ∈ S ∧ ∀ x ∈ S, ¬ ∀ i, (F x i).ltLU (F xBar i)

/-- Definitional unfolding of `Multiobjective.IsType1WeaklyPareto`. -/
theorem isType1WeaklyPareto_def {U ι α : Type*} [PartialOrder α]
    (S : Set U) (F : U → ι → ClosedInterval α) (xBar : U) :
    IsType1WeaklyPareto S F xBar = (xBar ∈ S ∧ ∀ x ∈ S, ¬ ∀ i, (F x i).ltLU (F xBar i)) := rfl

/-- Logical characterization of `Multiobjective.IsType1WeaklyPareto`. -/
@[simp, grind =]
theorem isType1WeaklyPareto_iff {U ι α : Type*} [PartialOrder α]
    {S : Set U} {F : U → ι → ClosedInterval α} {xBar : U} :
    IsType1WeaklyPareto S F xBar ↔ xBar ∈ S ∧ ∀ x ∈ S, ¬ ∀ i, (F x i).ltLU (F xBar i) := Iff.rfl

/-- Type-2 weakly $LU$-Pareto optimality on $S$: $\bar x \in S$ and no $x \in S$ satisfies
$F(x) \prec^s_{LU} F(\bar x)$. -/
def IsType2WeaklyPareto {U ι α : Type*} [Preorder α]
    (S : Set U) (F : U → ι → ClosedInterval α) (xBar : U) : Prop :=
  xBar ∈ S ∧ ∀ x ∈ S, ¬ IntervalVecStrictLtLU (F x) (F xBar)

/-- Definitional unfolding of `Multiobjective.IsType2WeaklyPareto`. -/
theorem isType2WeaklyPareto_def {U ι α : Type*} [Preorder α]
    (S : Set U) (F : U → ι → ClosedInterval α) (xBar : U) :
    IsType2WeaklyPareto S F xBar =
      (xBar ∈ S ∧ ∀ x ∈ S, ¬ IntervalVecStrictLtLU (F x) (F xBar)) := rfl

/-- Logical characterization of `Multiobjective.IsType2WeaklyPareto`. -/
@[simp, grind =]
theorem isType2WeaklyPareto_iff {U ι α : Type*} [Preorder α]
    {S : Set U} {F : U → ι → ClosedInterval α} {xBar : U} :
    IsType2WeaklyPareto S F xBar ↔
      xBar ∈ S ∧ ∀ x ∈ S, ¬ IntervalVecStrictLtLU (F x) (F xBar) := Iff.rfl

theorem IsType1Pareto.isType2Pareto {U ι α : Type*} [PartialOrder α]
    {S : Set U} {F : U → ι → ClosedInterval α} {xBar : U}
    (h : IsType1Pareto S F xBar) : IsType2Pareto S F xBar :=
  ⟨h.1, fun x hx ⟨hle, k, hstrict⟩ ↦ h.2 x hx ⟨hle, k, ClosedInterval.StrictLtLU.ltLU hstrict⟩⟩

theorem IsType2Pareto.isType2WeaklyPareto {U ι α : Type*} [PartialOrder α] [Nonempty ι]
    {S : Set U} {F : U → ι → ClosedInterval α} {xBar : U}
    (h : IsType2Pareto S F xBar) : IsType2WeaklyPareto S F xBar := by
  refine ⟨h.1, fun x hx hstrict ↦ ?_⟩
  obtain ⟨k⟩ := ‹Nonempty ι›
  exact h.2 x hx ⟨fun i ↦ (ClosedInterval.StrictLtLU.ltLU (hstrict i)).1, k, hstrict k⟩

theorem IsType1Pareto.isType1WeaklyPareto {U ι α : Type*} [PartialOrder α] [Nonempty ι]
    {S : Set U} {F : U → ι → ClosedInterval α} {xBar : U}
    (h : IsType1Pareto S F xBar) : IsType1WeaklyPareto S F xBar := by
  refine ⟨h.1, fun x hx hlt ↦ ?_⟩
  obtain ⟨k⟩ := ‹Nonempty ι›
  exact h.2 x hx ⟨fun i ↦ (hlt i).1, k, hlt k⟩

theorem IsType1WeaklyPareto.isType2WeaklyPareto {U ι α : Type*} [PartialOrder α]
    {S : Set U} {F : U → ι → ClosedInterval α} {xBar : U}
    (h : IsType1WeaklyPareto S F xBar) : IsType2WeaklyPareto S F xBar :=
  ⟨h.1, fun x hx hstrict ↦ h.2 x hx fun i ↦ ClosedInterval.StrictLtLU.ltLU (hstrict i)⟩

/-- Endpoint-doubled scalar objective $J(x)_{(i, 0)} = F_i(x)^L$, $J(x)_{(i, 1)} = F_i(x)^U$. -/
def endpointObj {U ι α : Type*} [LE α] (F : U → ι → ClosedInterval α) (x : U)
    (p : ι × Fin 2) : α :=
  if p.2 = 0 then (F x p.1).lower else (F x p.1).upper

@[simp, grind =]
theorem endpointObj_zero {U ι α : Type*} [LE α] (F : U → ι → ClosedInterval α) (x : U) (i : ι) :
    endpointObj F x (i, 0) = (F x i).lower := rfl

@[simp, grind =]
theorem endpointObj_one {U ι α : Type*} [LE α] (F : U → ι → ClosedInterval α) (x : U) (i : ι) :
    endpointObj F x (i, 1) = (F x i).upper := rfl

/-- Type-1 $LU$-Pareto efficiency is equivalent to standard multiobjective Pareto efficiency
(`Multiobjective.IsEfficient`) of the endpoint-doubled objective `endpointObj F`. -/
theorem isType1Pareto_iff_isEfficient_endpointObj {U ι α : Type*} [PartialOrder α]
    {S : Set U} {F : U → ι → ClosedInterval α} {xBar : U} :
    IsType1Pareto S F xBar ↔ IsEfficient S (endpointObj F) xBar := by
  rw [isType1Pareto_iff, isEfficient_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ not_congr ?_
  constructor
  · rintro ⟨hle, k, hlt⟩
    rw [Pi.lt_def]
    refine ⟨fun ⟨i, j⟩ ↦ ?_, ?_⟩
    · fin_cases j
      · exact (hle i).1
      · exact (hle i).2
    · rcases ClosedInterval.ltLU_iff_cases.1 hlt with ⟨hL, _⟩ | ⟨_, hU⟩
      · exact ⟨(k, 0), hL⟩
      · exact ⟨(k, 1), hU⟩
  · intro hlt
    rw [Pi.lt_def] at hlt
    obtain ⟨hle, ⟨k, j⟩, hstrict⟩ := hlt
    refine ⟨fun i ↦ ⟨hle (i, 0), hle (i, 1)⟩, k, ?_⟩
    fin_cases j
    · exact ClosedInterval.ltLU_iff_cases.2 (Or.inl ⟨hstrict, hle (k, 1)⟩)
    · exact ClosedInterval.ltLU_iff_cases.2 (Or.inr ⟨hle (k, 0), hstrict⟩)

/-- Type-2 weak $LU$-Pareto efficiency is equivalent to standard weak Pareto efficiency
(`Multiobjective.IsWeaklyEfficient`) of the endpoint-doubled objective `endpointObj F`. -/
theorem isType2WeaklyPareto_iff_isWeaklyEfficient_endpointObj {U ι α : Type*} [Preorder α]
    {S : Set U} {F : U → ι → ClosedInterval α} {xBar : U} :
    IsType2WeaklyPareto S F xBar ↔ IsWeaklyEfficient S (endpointObj F) xBar := by
  rw [isType2WeaklyPareto_iff, isWeaklyEfficient_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ not_congr ?_
  rw [intervalVecStrictLtLU_iff, stronglyDominates_iff]
  constructor
  · intro h ⟨i, j⟩
    fin_cases j
    · exact (h i).1
    · exact (h i).2
  · intro h i
    exact ⟨h (i, 0), h (i, 1)⟩

end VectorPareto

end Multiobjective
