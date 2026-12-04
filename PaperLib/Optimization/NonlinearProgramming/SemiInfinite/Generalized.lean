/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonlinearProgramming.SemiInfinite.Basic
public import Mathlib.Data.EReal.Basic

/-!
# Generalized Semi-Infinite Programming: Canonical Carrier, Value Functions, and SIP Bridge

This module defines the canonical generalized semi-infinite programming (GSIP) problem carrier
$$\min_{x \in X_0} f(x) \quad \text{subject to} \quad g_j(x, u) \ge 0 \quad
  \forall u \in U(x),\; \forall j \in \iota,$$
where the lower-level constraint index set $U(x) \subseteq U$ varies with the upper-level decision
variable $x \in X$:

1. **Core GSIP carrier (`GeneralizedSemiInfiniteProgram`)**: universe-polymorphic structure
   bundling `baseSet : Set X`, parametric lower-level set `indexSet : X → Set U`, objective
   `obj : X → ℝ`, and constraint family `constraint : X → U → ι → ℝ` (sign convention
   `0 ≤ constraint x u j`), together with `feasibleSet`, `IsFeasible`, `IsOptimal`,
   `IsRelaxedOptimal`, and lower-level subproblem minimality `IsSubproblemMin`.
2. **Extended-real and guarded real lower-level value functions**: `erealLowerValue : X → EReal`
   (evaluating to `⊤` when `indexSet x = ∅` or `ι` is empty, characterizing feasibility
   unconditionally via `0 ≤ erealLowerValue x`) and `lowerValue : X → ℝ` (characterizing lower
   bounds and feasibility under nonemptiness and `BddBelow`, and evaluating to the minimum over
   finite `ι` of lower-level subproblem optimal values).
3. **Bidirectional bridge to `SemiInfiniteProgram`**: `ofSemiInfinite` and `toSemiInfinite`
   reconciling constant-index-set GSIPs (`0 ≤ g_j(x, u)`) with
   `PaperLib.Optimization.SemiInfiniteProgram` (`g(x, u) ≤ 0`) up to exact feasibility and global
   optimality equivalence.
4. **Non-vacuity and sharpness**: concrete interval GSIP unique global optimality, vacuous
   feasibility at empty lower-level index sets (`U(x) = ∅`), and necessity of `BddBelow` in real
   infimum feasibility criteria.

## Main declarations

- `PaperLib.Optimization.GeneralizedSemiInfiniteProgram`,
  `PaperLib.Optimization.GeneralizedSemiInfiniteProgram.feasibleSet`,
  `PaperLib.Optimization.GeneralizedSemiInfiniteProgram.IsFeasible`,
  `PaperLib.Optimization.GeneralizedSemiInfiniteProgram.IsOptimal`,
  `PaperLib.Optimization.GeneralizedSemiInfiniteProgram.IsRelaxedOptimal`,
  `PaperLib.Optimization.GeneralizedSemiInfiniteProgram.IsSubproblemMin`,
  `PaperLib.Optimization.GeneralizedSemiInfiniteProgram.erealLowerValue`,
  `PaperLib.Optimization.GeneralizedSemiInfiniteProgram.lowerValue`.
- `PaperLib.Optimization.GeneralizedSemiInfiniteProgram.ofSemiInfinite`,
  `PaperLib.Optimization.GeneralizedSemiInfiniteProgram.toSemiInfinite`,
  `PaperLib.Optimization.GeneralizedSemiInfiniteProgram.isOptimal_ofSemiInfinite_iff`,
  `PaperLib.Optimization.GeneralizedSemiInfiniteProgram.isOptimal_toSemiInfinite_iff`.
- `PaperLib.Optimization.exists_unique_isOptimal_interval_gsip`,
  `PaperLib.Optimization.isFeasible_empty_indexSet_interval_gsip`,
  `PaperLib.Optimization.exists_unbdd_lowerValue_not_isFeasible_gsip`.
-/

public section

open Set

namespace PaperLib.Optimization

/-- A generalized semi-infinite programming (GSIP) problem minimizing `obj : X → ℝ` over
`x ∈ baseSet` subject to `0 ≤ constraint x u j` for all `j : ι` and all `u ∈ indexSet x`. -/
@[ext]
structure GeneralizedSemiInfiniteProgram (X U ι : Type*) where
  /-- Upper-level base constraint set `X₀ ⊆ X`. -/
  baseSet : Set X
  /-- Decision-dependent lower-level index set `U(x) ⊆ U`. -/
  indexSet : X → Set U
  /-- Upper-level objective function `f : X → ℝ`. -/
  obj : X → ℝ
  /-- Parametric lower-level constraint family `g(x, u, j) ≥ 0`. -/
  constraint : X → U → ι → ℝ

namespace GeneralizedSemiInfiniteProgram

/-! ### 1. Feasibility, Optimality, and Lower-Level Value Functions -/

section Basic

variable {X U ι : Type*}

/-- The feasible set `{x ∈ P.baseSet | ∀ j, ∀ u ∈ P.indexSet x, 0 ≤ P.constraint x u j}`. -/
def feasibleSet (P : GeneralizedSemiInfiniteProgram X U ι) : Set X :=
  {x ∈ P.baseSet | ∀ j, ∀ u ∈ P.indexSet x, 0 ≤ P.constraint x u j}

/-- Definitional unfolding of `GeneralizedSemiInfiniteProgram.feasibleSet`. -/
theorem feasibleSet_def (P : GeneralizedSemiInfiniteProgram X U ι) :
    P.feasibleSet = {x ∈ P.baseSet | ∀ j, ∀ u ∈ P.indexSet x, 0 ≤ P.constraint x u j} := by
  rfl

@[grind =]
theorem mem_feasibleSet_iff {P : GeneralizedSemiInfiniteProgram X U ι} {x : X} :
    x ∈ P.feasibleSet ↔ x ∈ P.baseSet ∧ ∀ j, ∀ u ∈ P.indexSet x, 0 ≤ P.constraint x u j := by
  rfl

/-- Predicate stating that `x` is feasible for the GSIP `P`. -/
def IsFeasible (P : GeneralizedSemiInfiniteProgram X U ι) (x : X) : Prop :=
  x ∈ P.feasibleSet

/-- Definitional unfolding of `GeneralizedSemiInfiniteProgram.IsFeasible`. -/
theorem isFeasible_def (P : GeneralizedSemiInfiniteProgram X U ι) (x : X) :
    P.IsFeasible x = (x ∈ P.feasibleSet) := by
  rfl

@[grind =]
theorem isFeasible_iff {P : GeneralizedSemiInfiniteProgram X U ι} {x : X} :
    P.IsFeasible x ↔ x ∈ P.baseSet ∧ ∀ j, ∀ u ∈ P.indexSet x, 0 ≤ P.constraint x u j := by
  rfl

/-- Every feasible point belongs to `P.baseSet`. -/
theorem feasibleSet_subset_baseSet (P : GeneralizedSemiInfiniteProgram X U ι) :
    P.feasibleSet ⊆ P.baseSet :=
  fun _ hx ↦ (mem_feasibleSet_iff.1 hx).1

/-- Any point `x ∈ P.baseSet` with empty lower-level index set `P.indexSet x = ∅` is
automatically feasible for `P`. -/
theorem isFeasible_of_indexSet_eq_empty {P : GeneralizedSemiInfiniteProgram X U ι} {x : X}
    (hx : x ∈ P.baseSet) (hempty : P.indexSet x = ∅) :
    P.IsFeasible x :=
  isFeasible_iff.2 ⟨hx, fun _ u hu ↦ absurd (hempty ▸ hu) (notMem_empty u)⟩

/-- Predicate stating that `x` is a global optimal solution of `P`. -/
def IsOptimal (P : GeneralizedSemiInfiniteProgram X U ι) (x : X) : Prop :=
  P.IsFeasible x ∧ IsMinOn P.obj P.feasibleSet x

/-- Definitional unfolding of `GeneralizedSemiInfiniteProgram.IsOptimal`. -/
theorem isOptimal_def (P : GeneralizedSemiInfiniteProgram X U ι) (x : X) :
    P.IsOptimal x = (P.IsFeasible x ∧ IsMinOn P.obj P.feasibleSet x) := by
  rfl

@[simp, grind =]
theorem isOptimal_iff {P : GeneralizedSemiInfiniteProgram X U ι} {x : X} :
    P.IsOptimal x ↔ P.IsFeasible x ∧ IsMinOn P.obj P.feasibleSet x := by
  rfl

/-- An optimal point achieves an objective value no larger than any feasible point. -/
theorem obj_le_of_isOptimal {P : GeneralizedSemiInfiniteProgram X U ι} {x y : X}
    (hx : P.IsOptimal x) (hy : P.IsFeasible y) :
    P.obj x ≤ P.obj y :=
  isMinOn_iff.1 (isOptimal_iff.1 hx).2 y (isFeasible_def P y ▸ hy)

/-- Predicate stating that `x` minimizes `P.obj` over a relaxed feasible set `F : Set X`. -/
def IsRelaxedOptimal (P : GeneralizedSemiInfiniteProgram X U ι) (F : Set X) (x : X) : Prop :=
  x ∈ F ∧ IsMinOn P.obj F x

/-- Definitional unfolding of `GeneralizedSemiInfiniteProgram.IsRelaxedOptimal`. -/
theorem isRelaxedOptimal_def (P : GeneralizedSemiInfiniteProgram X U ι) (F : Set X) (x : X) :
    P.IsRelaxedOptimal F x = (x ∈ F ∧ IsMinOn P.obj F x) := by
  rfl

@[simp, grind =]
theorem isRelaxedOptimal_iff {P : GeneralizedSemiInfiniteProgram X U ι} {F : Set X} {x : X} :
    P.IsRelaxedOptimal F x ↔ x ∈ F ∧ IsMinOn P.obj F x := by
  rfl

/-- Relaxation lower bound: if `P.feasibleSet ⊆ F` and `x` minimizes `P.obj` on `F`, then
`P.obj x ≤ P.obj y` for every `y ∈ P.feasibleSet`. -/
theorem obj_le_of_isRelaxedOptimal {P : GeneralizedSemiInfiniteProgram X U ι} {F : Set X}
    {x y : X} (hF : P.feasibleSet ⊆ F) (hx : P.IsRelaxedOptimal F x) (hy : P.IsFeasible y) :
    P.obj x ≤ P.obj y :=
  isMinOn_iff.1 (isRelaxedOptimal_iff.1 hx).2 y (hF (isFeasible_def P y ▸ hy))

/-- Monotonicity of relaxed optimal values under nested relaxations `F₂ ⊆ F₁`. -/
theorem obj_le_of_isRelaxedOptimal_of_subset {P : GeneralizedSemiInfiniteProgram X U ι}
    {F₁ F₂ : Set X} {x₁ x₂ : X} (hsub : F₂ ⊆ F₁) (hx₁ : P.IsRelaxedOptimal F₁ x₁)
    (hx₂ : P.IsRelaxedOptimal F₂ x₂) :
    P.obj x₁ ≤ P.obj x₂ :=
  isMinOn_iff.1 (isRelaxedOptimal_iff.1 hx₁).2 x₂ (hsub (isRelaxedOptimal_iff.1 hx₂).1)

/-- Optimality promotion: if `P.feasibleSet ⊆ F` and a minimizer `x` on `F` is feasible for `P`,
then `x` is globally optimal for `P`. -/
theorem isOptimal_of_isRelaxedOptimal {P : GeneralizedSemiInfiniteProgram X U ι} {F : Set X}
    {x : X} (hF : P.feasibleSet ⊆ F) (hx : P.IsRelaxedOptimal F x) (hfeas : P.IsFeasible x) :
    P.IsOptimal x :=
  isOptimal_iff.2 ⟨hfeas, isMinOn_iff.2 fun y hy ↦
    P.obj_le_of_isRelaxedOptimal hF hx (isFeasible_def P y ▸ hy)⟩

/-- Lower-level minimality predicate for subproblem `(Q_{x,j})`: `u ∈ P.indexSet x` minimizes
`v ↦ P.constraint x v j` over `P.indexSet x`. -/
def IsSubproblemMin (P : GeneralizedSemiInfiniteProgram X U ι) (x : X) (j : ι) (u : U) : Prop :=
  u ∈ P.indexSet x ∧ IsMinOn (fun v ↦ P.constraint x v j) (P.indexSet x) u

/-- Definitional unfolding of `GeneralizedSemiInfiniteProgram.IsSubproblemMin`. -/
theorem isSubproblemMin_def (P : GeneralizedSemiInfiniteProgram X U ι) (x : X) (j : ι) (u : U) :
    P.IsSubproblemMin x j u =
      (u ∈ P.indexSet x ∧ IsMinOn (fun v ↦ P.constraint x v j) (P.indexSet x) u) := by
  rfl

@[simp, grind =]
theorem isSubproblemMin_iff {P : GeneralizedSemiInfiniteProgram X U ι} {x : X} {j : ι} {u : U} :
    P.IsSubproblemMin x j u ↔
      u ∈ P.indexSet x ∧ IsMinOn (fun v ↦ P.constraint x v j) (P.indexSet x) u := by
  rfl

/-- Extended-real lower-level value function `inf_{j ∈ ι, u ∈ P.indexSet x} g_j(x, u)` in `EReal`,
evaluating to `⊤` when `P.indexSet x = ∅` or `ι` is empty. -/
noncomputable def erealLowerValue (P : GeneralizedSemiInfiniteProgram X U ι) (x : X) : EReal :=
  sInf ((fun q : U × ι ↦ (P.constraint x q.1 q.2 : EReal)) '' (P.indexSet x ×ˢ Set.univ))

/-- Definitional unfolding of `GeneralizedSemiInfiniteProgram.erealLowerValue`. -/
theorem erealLowerValue_def (P : GeneralizedSemiInfiniteProgram X U ι) (x : X) :
    P.erealLowerValue x =
      sInf ((fun q : U × ι ↦ (P.constraint x q.1 q.2 : EReal)) '' (P.indexSet x ×ˢ Set.univ)) := by
  rfl

/-- When `P.indexSet x = ∅`, `P.erealLowerValue x` equals `⊤`. -/
@[simp]
theorem erealLowerValue_eq_top_of_empty (P : GeneralizedSemiInfiniteProgram X U ι) {x : X}
    (hempty : P.indexSet x = ∅) :
    P.erealLowerValue x = ⊤ := by
  simp [erealLowerValue_def, hempty]

/-- Universal lower-bound characterization of `P.erealLowerValue x` in `EReal`. -/
theorem le_erealLowerValue_iff {P : GeneralizedSemiInfiniteProgram X U ι} {x : X} {r : EReal} :
    r ≤ P.erealLowerValue x ↔ ∀ j, ∀ u ∈ P.indexSet x, r ≤ (P.constraint x u j : EReal) := by
  rw [erealLowerValue_def, le_sInf_iff]
  exact ⟨fun h j u hu ↦ h _ ⟨(u, j), ⟨hu, trivial⟩, rfl⟩,
    by rintro h _ ⟨⟨u, j⟩, ⟨hu, _⟩, rfl⟩; exact h j u hu⟩

/-- Upper-bound inequality `P.erealLowerValue x ≤ (P.constraint x u j : EReal)` for every
`u ∈ P.indexSet x` and `j : ι`. -/
theorem erealLowerValue_le {P : GeneralizedSemiInfiniteProgram X U ι} {x : X} {u : U} (j : ι)
    (hu : u ∈ P.indexSet x) :
    P.erealLowerValue x ≤ (P.constraint x u j : EReal) := by
  rw [erealLowerValue_def]
  exact sInf_le ⟨(u, j), ⟨hu, trivial⟩, rfl⟩

/-- Unconditional `EReal` feasibility characterization: `x` is feasible for `P` iff `x ∈ P.baseSet`
and `0 ≤ P.erealLowerValue x`. -/
theorem isFeasible_iff_erealLowerValue_nonneg {P : GeneralizedSemiInfiniteProgram X U ι} {x : X} :
    P.IsFeasible x ↔ x ∈ P.baseSet ∧ 0 ≤ P.erealLowerValue x := by
  rw [isFeasible_iff, le_erealLowerValue_iff]
  simp only [EReal.coe_nonneg]

/-- Exact `EReal` evaluation `P.erealLowerValue x = (P.constraint x (u j₀) j₀ : EReal)` when `u j`
solves subproblem `j` and `j₀` attains the smallest subproblem value. -/
theorem erealLowerValue_eq_of_isSubproblemMin {P : GeneralizedSemiInfiniteProgram X U ι} {x : X}
    {u : ι → U} (hmin : ∀ j, P.IsSubproblemMin x j (u j)) {j₀ : ι}
    (hj₀ : ∀ j, P.constraint x (u j₀) j₀ ≤ P.constraint x (u j) j) :
    P.erealLowerValue x = (P.constraint x (u j₀) j₀ : EReal) := by
  refine le_antisymm (P.erealLowerValue_le j₀ (isSubproblemMin_iff.1 (hmin j₀)).1) ?_
  rw [P.le_erealLowerValue_iff]
  intro j v hv
  have hle : P.constraint x (u j₀) j₀ ≤ P.constraint x v j :=
    (hj₀ j).trans (isMinOn_iff.1 (isSubproblemMin_iff.1 (hmin j)).2 v hv)
  exact EReal.coe_le_coe_iff.2 hle

/-- Real-valued lower-level value function `v(x) = inf_{j ∈ ι, u ∈ P.indexSet x} g_j(x, u)`,
intended for nonempty index sets on which the constraint image is bounded below. -/
noncomputable def lowerValue (P : GeneralizedSemiInfiniteProgram X U ι) (x : X) : ℝ :=
  sInf ((fun q : U × ι ↦ P.constraint x q.1 q.2) '' (P.indexSet x ×ˢ Set.univ))

/-- Definitional unfolding of `GeneralizedSemiInfiniteProgram.lowerValue`. -/
theorem lowerValue_def (P : GeneralizedSemiInfiniteProgram X U ι) (x : X) :
    P.lowerValue x =
      sInf ((fun q : U × ι ↦ P.constraint x q.1 q.2) '' (P.indexSet x ×ˢ Set.univ)) := by
  rfl

/-- Every constraint value `P.constraint x u j` (`u ∈ P.indexSet x`) bounds `P.lowerValue x` from
above whenever the image is bounded below. -/
theorem lowerValue_le {P : GeneralizedSemiInfiniteProgram X U ι} {x : X} {u : U} {j : ι}
    (hbdd : BddBelow
      ((fun q : U × ι ↦ P.constraint x q.1 q.2) '' (P.indexSet x ×ˢ Set.univ)))
    (hu : u ∈ P.indexSet x) :
    P.lowerValue x ≤ P.constraint x u j := by
  rw [lowerValue_def]
  exact csInf_le hbdd ⟨(u, j), ⟨hu, trivial⟩, rfl⟩

/-- Lower-bound characterization of `P.lowerValue x` when `P.indexSet x` and `ι` are nonempty
and the constraint values are bounded below. -/
theorem le_lowerValue_iff {P : GeneralizedSemiInfiniteProgram X U ι} {x : X} {c : ℝ}
    (hU : (P.indexSet x).Nonempty) (hι : Nonempty ι)
    (hbdd : BddBelow
      ((fun q : U × ι ↦ P.constraint x q.1 q.2) '' (P.indexSet x ×ˢ Set.univ))) :
    c ≤ P.lowerValue x ↔ ∀ j, ∀ u ∈ P.indexSet x, c ≤ P.constraint x u j := by
  obtain ⟨u₀, hu₀⟩ := hU
  obtain ⟨j₀⟩ := hι
  have hne : ((fun q : U × ι ↦ P.constraint x q.1 q.2) '' (P.indexSet x ×ˢ Set.univ)).Nonempty :=
    ⟨P.constraint x u₀ j₀, (u₀, j₀), ⟨hu₀, trivial⟩, rfl⟩
  rw [lowerValue_def, le_csInf_iff hbdd hne]
  exact ⟨fun h j u hu ↦ h _ ⟨(u, j), ⟨hu, trivial⟩, rfl⟩, by
    rintro h _ ⟨⟨u, j⟩, ⟨hu, _⟩, hy⟩
    rw [← hy]
    exact h j u hu⟩

/-- Guarded real-valued feasibility criterion via `P.lowerValue x`. -/
theorem isFeasible_iff_lowerValue_nonneg {P : GeneralizedSemiInfiniteProgram X U ι} {x : X}
    (hU : (P.indexSet x).Nonempty) (hι : Nonempty ι)
    (hbdd : BddBelow
      ((fun q : U × ι ↦ P.constraint x q.1 q.2) '' (P.indexSet x ×ˢ Set.univ))) :
    P.IsFeasible x ↔ x ∈ P.baseSet ∧ 0 ≤ P.lowerValue x := by
  rw [isFeasible_iff, le_lowerValue_iff hU hι hbdd]

/-- When `ι` is finite and nonempty and `u j` minimizes `P.constraint x · j` on `P.indexSet x` for
each `j : ι`, `c ≤ P.lowerValue x` iff `c ≤ P.constraint x (u j) j` for all `j : ι`. -/
theorem le_lowerValue_iff_of_isSubproblemMin [Finite ι]
    {P : GeneralizedSemiInfiniteProgram X U ι} {x : X} {u : ι → U}
    (hmin : ∀ j, P.IsSubproblemMin x j (u j)) (hι : Nonempty ι) {c : ℝ} :
    c ≤ P.lowerValue x ↔ ∀ j, c ≤ P.constraint x (u j) j := by
  classical
  cases nonempty_fintype ι
  obtain ⟨j₀⟩ := hι
  have hU : (P.indexSet x).Nonempty := ⟨u j₀, (isSubproblemMin_iff.1 (hmin j₀)).1⟩
  obtain ⟨j_min, -, hj_min⟩ := Finset.univ.exists_min_image
    (fun j ↦ P.constraint x (u j) j) ⟨j₀, Finset.mem_univ j₀⟩
  have hbdd : BddBelow
      ((fun q : U × ι ↦ P.constraint x q.1 q.2) '' (P.indexSet x ×ˢ Set.univ)) := by
    refine ⟨P.constraint x (u j_min) j_min, ?_⟩
    rintro _ ⟨⟨v, j⟩, ⟨hv, _⟩, rfl⟩
    exact (hj_min j (Finset.mem_univ j)).trans
      (isMinOn_iff.1 (isSubproblemMin_iff.1 (hmin j)).2 v hv)
  rw [P.le_lowerValue_iff hU ⟨j₀⟩ hbdd]
  exact ⟨fun h j ↦ h j (u j) (isSubproblemMin_iff.1 (hmin j)).1,
    fun h j v hv ↦ (h j).trans (isMinOn_iff.1 (isSubproblemMin_iff.1 (hmin j)).2 v hv)⟩

/-- Exact evaluation `P.lowerValue x = P.constraint x (u j₀) j₀` when `j₀` attains the minimum of
the lower-level optimal values `j ↦ P.constraint x (u j) j` over finite `ι`. -/
theorem lowerValue_eq_of_isSubproblemMin [Finite ι]
    {P : GeneralizedSemiInfiniteProgram X U ι} {x : X} {u : ι → U}
    (hmin : ∀ j, P.IsSubproblemMin x j (u j)) {j₀ : ι}
    (hj₀ : ∀ j, P.constraint x (u j₀) j₀ ≤ P.constraint x (u j) j) :
    P.lowerValue x = P.constraint x (u j₀) j₀ := by
  have hι : Nonempty ι := ⟨j₀⟩
  have hle : P.constraint x (u j₀) j₀ ≤ P.lowerValue x :=
    (P.le_lowerValue_iff_of_isSubproblemMin hmin hι).2 hj₀
  have hge : P.lowerValue x ≤ P.constraint x (u j₀) j₀ := by
    refine P.lowerValue_le ⟨P.constraint x (u j₀) j₀, ?_⟩ (isSubproblemMin_iff.1 (hmin j₀)).1
    rintro _ ⟨⟨v, j⟩, ⟨hv, _⟩, rfl⟩
    exact (hj₀ j).trans (isMinOn_iff.1 (isSubproblemMin_iff.1 (hmin j)).2 v hv)
  exact le_antisymm hge hle

end Basic

/-! ### 2. Bidirectional Bridge to `SemiInfiniteProgram` -/

section SemiInfiniteBridge

/-- Embeds a `SemiInfiniteProgram X U` (convention `g(x, u) ≤ 0`) into a
`GeneralizedSemiInfiniteProgram X U Unit` (convention `0 ≤ -g(x, u)` and constant `U`). -/
def ofSemiInfinite {X U : Type*} (S : SemiInfiniteProgram X U) :
    GeneralizedSemiInfiniteProgram X U Unit where
  baseSet := S.baseSet
  indexSet _ := S.indexSet
  obj := S.obj
  constraint x u _ := -S.constraint x u

/-- Definitional unfolding of `GeneralizedSemiInfiniteProgram.ofSemiInfinite`. -/
theorem ofSemiInfinite_def {X U : Type*} (S : SemiInfiniteProgram X U) :
    ofSemiInfinite S =
      { baseSet := S.baseSet
        indexSet := fun _ ↦ S.indexSet
        obj := S.obj
        constraint := fun x u _ ↦ -S.constraint x u } := by
  rfl

@[simp, grind =]
theorem ofSemiInfinite_baseSet {X U : Type*} (S : SemiInfiniteProgram X U) :
    (ofSemiInfinite S).baseSet = S.baseSet := by
  rfl

@[simp, grind =]
theorem ofSemiInfinite_indexSet {X U : Type*} (S : SemiInfiniteProgram X U) (x : X) :
    (ofSemiInfinite S).indexSet x = S.indexSet := by
  rfl

@[simp, grind =]
theorem ofSemiInfinite_obj {X U : Type*} (S : SemiInfiniteProgram X U) :
    (ofSemiInfinite S).obj = S.obj := by
  rfl

@[simp, grind =]
theorem ofSemiInfinite_constraint {X U : Type*} (S : SemiInfiniteProgram X U) (x : X) (u : U)
    (j : Unit) :
    (ofSemiInfinite S).constraint x u j = -S.constraint x u := by
  rfl

/-- Feasibility equivalence between `SemiInfiniteProgram` and `ofSemiInfinite`. -/
theorem isFeasible_ofSemiInfinite_iff {X U : Type*} {S : SemiInfiniteProgram X U} {x : X} :
    (ofSemiInfinite S).IsFeasible x ↔ S.IsFeasible x := by
  simp [isFeasible_iff, SemiInfiniteProgram.isFeasible_iff,
    SemiInfiniteProgram.mem_feasibleSet_iff]

/-- Global optimality equivalence between `SemiInfiniteProgram` and `ofSemiInfinite`. -/
theorem isOptimal_ofSemiInfinite_iff {X U : Type*} {S : SemiInfiniteProgram X U} {x : X} :
    (ofSemiInfinite S).IsOptimal x ↔ S.IsOptimal x := by
  have hset : (ofSemiInfinite S).feasibleSet = S.feasibleSet := by
    ext y
    rw [← isFeasible_def, ← SemiInfiniteProgram.isFeasible_def]
    exact isFeasible_ofSemiInfinite_iff
  rw [isOptimal_iff, SemiInfiniteProgram.isOptimal_iff, hset, ofSemiInfinite_obj,
    isFeasible_ofSemiInfinite_iff, SemiInfiniteProgram.isFeasible_def]

/-- Converts a GSIP whose index set `P.indexSet x` is constant (`= U₀`) on `P.baseSet` into an
equivalent `SemiInfiniteProgram X (U × ι)` with flipped constraint `-P.constraint x q.1 q.2`. -/
def toSemiInfinite {X U ι : Type*} (P : GeneralizedSemiInfiniteProgram X U ι) (U₀ : Set U) :
    SemiInfiniteProgram X (U × ι) where
  baseSet := P.baseSet
  indexSet := U₀ ×ˢ Set.univ
  obj := P.obj
  constraint x q := -P.constraint x q.1 q.2

/-- Definitional unfolding of `GeneralizedSemiInfiniteProgram.toSemiInfinite`. -/
theorem toSemiInfinite_def {X U ι : Type*} (P : GeneralizedSemiInfiniteProgram X U ι)
    (U₀ : Set U) :
    P.toSemiInfinite U₀ =
      { baseSet := P.baseSet
        indexSet := U₀ ×ˢ Set.univ
        obj := P.obj
        constraint := fun x q ↦ -P.constraint x q.1 q.2 } := by
  rfl

@[simp, grind =]
theorem toSemiInfinite_baseSet {X U ι : Type*} (P : GeneralizedSemiInfiniteProgram X U ι)
    (U₀ : Set U) :
    (P.toSemiInfinite U₀).baseSet = P.baseSet := by
  rfl

@[simp, grind =]
theorem toSemiInfinite_indexSet {X U ι : Type*} (P : GeneralizedSemiInfiniteProgram X U ι)
    (U₀ : Set U) :
    (P.toSemiInfinite U₀).indexSet = U₀ ×ˢ Set.univ := by
  rfl

@[simp, grind =]
theorem toSemiInfinite_obj {X U ι : Type*} (P : GeneralizedSemiInfiniteProgram X U ι)
    (U₀ : Set U) :
    (P.toSemiInfinite U₀).obj = P.obj := by
  rfl

@[simp, grind =]
theorem toSemiInfinite_constraint {X U ι : Type*} (P : GeneralizedSemiInfiniteProgram X U ι)
    (U₀ : Set U) (x : X) (q : U × ι) :
    (P.toSemiInfinite U₀).constraint x q = -P.constraint x q.1 q.2 := by
  rfl

/-- Feasibility equivalence when `P.indexSet x = U₀` for all `x ∈ P.baseSet`. -/
theorem isFeasible_toSemiInfinite_iff {X U ι : Type*} {P : GeneralizedSemiInfiniteProgram X U ι}
    {U₀ : Set U} (hconst : ∀ x ∈ P.baseSet, P.indexSet x = U₀) {x : X} :
    (P.toSemiInfinite U₀).IsFeasible x ↔ P.IsFeasible x := by
  simp only [SemiInfiniteProgram.isFeasible_iff, SemiInfiniteProgram.mem_feasibleSet_iff,
    toSemiInfinite_baseSet, toSemiInfinite_indexSet, toSemiInfinite_constraint, mem_prod, mem_univ,
    and_true, neg_nonpos, isFeasible_iff, Prod.forall]
  refine and_congr_right fun hx ↦ ?_
  rw [hconst x hx]
  exact ⟨fun h j u hu ↦ h u j hu, fun h u j hu ↦ h j u hu⟩

/-- Global optimality equivalence when `P.indexSet x = U₀` for all `x ∈ P.baseSet`. -/
theorem isOptimal_toSemiInfinite_iff {X U ι : Type*} {P : GeneralizedSemiInfiniteProgram X U ι}
    {U₀ : Set U} (hconst : ∀ x ∈ P.baseSet, P.indexSet x = U₀) {x : X} :
    (P.toSemiInfinite U₀).IsOptimal x ↔ P.IsOptimal x := by
  have hset : (P.toSemiInfinite U₀).feasibleSet = P.feasibleSet := by
    ext y
    exact SemiInfiniteProgram.isFeasible_def _ y ▸ isFeasible_def P y ▸
      isFeasible_toSemiInfinite_iff hconst
  simp only [SemiInfiniteProgram.isOptimal_iff, isOptimal_iff, ← hset, toSemiInfinite_obj]
  exact and_congr_left fun _ ↦ SemiInfiniteProgram.isFeasible_iff.symm.trans
    (isFeasible_toSemiInfinite_iff hconst)

end SemiInfiniteBridge

end GeneralizedSemiInfiniteProgram

/-! ### 3. Concrete Non-Vacuity and Hypothesis Sharpness -/

section Sharpness

/-- Concrete parametric GSIP on `ℝ` minimizing `x` over `x ∈ [0, 2]` subject to `0 ≤ x - u` for all
`u ∈ [1 - x, 1]`, admitting `x = 1` as its unique global minimizer. -/
theorem exists_unique_isOptimal_interval_gsip :
    let P : GeneralizedSemiInfiniteProgram ℝ ℝ Unit :=
      { baseSet := Set.Icc 0 2
        indexSet := fun x ↦ Set.Icc (1 - x) 1
        obj := fun x ↦ x
        constraint := fun x u _ ↦ x - u }
    ∀ x : ℝ, P.IsOptimal x ↔ x = 1 := by
  intro P x
  have h1 : P.IsFeasible 1 := by
    rw [GeneralizedSemiInfiniteProgram.isFeasible_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, fun _ u hu ↦ ?_⟩
    linarith [hu.2]
  constructor
  · intro hx
    obtain ⟨⟨hx_base, hx_con⟩, hx_min⟩ := GeneralizedSemiInfiniteProgram.isOptimal_iff.1 hx
    have hge1 : 1 ≤ x := by
      by_cases hlt : x < 1
      · exfalso
        have hmem : (1 : ℝ) ∈ P.indexSet x := ⟨by linarith [hx_base.1], le_rfl⟩
        have hc : 0 ≤ x - 1 := hx_con () 1 hmem
        linarith
      · linarith
    have hle1 : x ≤ 1 :=
      isMinOn_iff.1 hx_min 1 (GeneralizedSemiInfiniteProgram.isFeasible_def P 1 ▸ h1)
    linarith
  · rintro rfl
    refine GeneralizedSemiInfiniteProgram.isOptimal_iff.2 ⟨h1, isMinOn_iff.2 fun y hy ↦ ?_⟩
    rw [GeneralizedSemiInfiniteProgram.mem_feasibleSet_iff] at hy
    by_cases hlt : y < 1
    · exfalso
      have hmem : (1 : ℝ) ∈ P.indexSet y := ⟨by linarith [hy.1.1], le_rfl⟩
      have hc : 0 ≤ y - 1 := hy.2 () 1 hmem
      linarith
    · change (1 : ℝ) ≤ y; linarith

/-- Vacuous feasibility at an empty lower-level index set: when `U(0) = {u | 0 ≤ u ∧ u ≤ -1} = ∅`,
`x = 0` is feasible even for strictly negative constraint `g(x, u) = -1`. -/
theorem isFeasible_empty_indexSet_interval_gsip :
    ({ baseSet := Set.Icc (0 : ℝ) 1
       indexSet := fun x ↦ {u : ℝ | x ≤ u ∧ u ≤ x - 1}
       obj := fun x ↦ x
       constraint := fun _ _ (_ : Unit) ↦ -1 } :
        GeneralizedSemiInfiniteProgram ℝ ℝ Unit).IsFeasible 0 := by
  refine GeneralizedSemiInfiniteProgram.isFeasible_of_indexSet_eq_empty ⟨le_rfl, zero_le_one⟩ ?_
  ext u
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  linarith

/-- Sharpness of `BddBelow` in `GeneralizedSemiInfiniteProgram.isFeasible_iff_lowerValue_nonneg`:
for `U(0) = [0, ∞)` and `g(0, u) = -u`, `0 ≤ P.lowerValue 0` holds via real `sInf` defaulting to
`0` on unbounded-below sets, whereas `P.erealLowerValue 0 = ⊥` and `0` is infeasible. -/
theorem exists_unbdd_lowerValue_not_isFeasible_gsip :
    let P : GeneralizedSemiInfiniteProgram ℝ ℝ Unit :=
      { baseSet := {0}
        indexSet := fun _ ↦ Set.Ici 0
        obj := fun x ↦ x
        constraint := fun _ u _ ↦ -u }
    0 ∈ P.baseSet ∧ (P.indexSet 0).Nonempty ∧ 0 ≤ P.lowerValue 0 ∧ ¬ P.IsFeasible 0 := by
  intro P
  refine ⟨rfl, ⟨0, le_rfl⟩, ?_, fun hfeas ↦ ?_⟩
  · rw [GeneralizedSemiInfiniteProgram.lowerValue_def]
    refine (Real.sInf_of_not_bddBelow ?_).ge
    intro ⟨m, hm⟩
    have hle := hm ⟨(max 0 (1 - m), ()), ⟨le_max_left _ _, trivial⟩, rfl⟩
    change m ≤ -max 0 (1 - m) at hle
    linarith [le_max_right 0 (1 - m)]
  · rw [GeneralizedSemiInfiniteProgram.isFeasible_iff] at hfeas
    have h1 : 0 ≤ -(1 : ℝ) := hfeas.2 () 1 (by simp [P])
    linarith

end Sharpness

end PaperLib.Optimization
