/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Analysis.Convex.SublevelCoercivity
import PaperLib.Optimization.Convex.PolyhedralErrorBound
import PaperLib.Optimization.GameTheory.VariationalInequality
import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
import PaperLib.Optimization.NonlinearProgramming.MFCQ
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Partial Calmness, Exact Penalization, and Bilevel KKT Conditions

Reusable theory for optimistic bilevel optimization programs
$\min_{x, y} \{ F(x, y) \mid G(x, y) \le 0,\ g(x, y) \le 0,\ y \in S(x) \}$
via the lower-level value function (LLVF) reformulation and Ye–Zhu partial calmness:

1. **Optimistic bilevel programs and LLVF**: `OptimisticProgram`, `lowerFeasibleSet`,
   `lowerOptSet`, `lowerValueFn`, `jointFeasibleSet`, `bilevelFeasibleSet`, `llvfFeasibleSet`.
2. **Partial calmness and Ye–Zhu exact penalization**: `IsPartiallyCalmAt`, `partialPenaltyObj`,
   and `isPartiallyCalmAt_iff_exists_threshold_isLocalMinOn`.
3. **Bilevel KKT necessity**: `IsFullyConvex`, `HasLowerMFCQ`, `HasUpperMFCQ`, `IsBilevelKKT`,
   and `exists_bilevelKKT_of_isPartiallyCalmAt`.
4. **Uniform Hoffman bound and MMZ20 theorem**: `exists_uniform_hoffman_bound`,
   `isPartiallyCalmAt_of_linear_lowerLevel`, and
   `exists_bilevelKKT_of_isLocalMinOn_linear_lowerLevel`.
5. **Concrete witnesses on `ℝ`**: positive linear lower-level KKT witness and Ye–Zhu
   non-calmness witness at `(0, 1)`.

## Main declarations

- `Optimization.Bilevel.OptimisticProgram`, `lowerFeasibleSet`, `lowerOptSet`, `lowerValueFn`,
  `jointFeasibleSet`, `bilevelFeasibleSet`, `llvfFeasibleSet`,
  `bilevelFeasibleSet_eq_llvfFeasibleSet_of_bddBelow`
- `IsPartiallyCalmAt`, `partialPenaltyObj`, `isPartiallyCalmAt_of_isLocalMinOn_partialPenaltyObj`,
  `exists_threshold_isLocalMinOn_of_isPartiallyCalmAt`,
  `isPartiallyCalmAt_iff_exists_threshold_isLocalMinOn`
- `IsFullyConvex`, `HasLowerMFCQ`, `HasUpperMFCQ`, `IsBilevelKKT`,
  `exists_bilevelKKT_of_isLocalMinOn_partialPenaltyObj`, `exists_bilevelKKT_of_isPartiallyCalmAt`
- `Optimization.Bilevel.exists_uniform_hoffman_bound`,
  `isPartiallyCalmAt_of_linear_lowerLevel_of_lipschitz`, `isPartiallyCalmAt_of_linear_lowerLevel`,
  `exists_bilevelKKT_of_isLocalMinOn_linear_lowerLevel`
- `Optimization.Bilevel.exists_linear_lowerLevel_bilevelKKT_witness`,
  `Optimization.Bilevel.exists_not_isPartiallyCalmAt_localMin_witness`
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology Gradient InnerProductSpace ContDiff

namespace Optimization.Bilevel

/-! ### 1. Optimistic Bilevel Programs and the Lower-Level Value Function -/

/-- An optimistic bilevel optimization program minimizing `upperObj (x, y)` subject to upper
inequality constraints `upperIneq i (x, y) ≤ 0` and lower-level optimality of `y` for minimizing
`lowerObj (x, y)` subject to `lowerIneq j (x, y) ≤ 0`. -/
@[ext]
structure OptimisticProgram (X Y ιU ιL : Type*) where
  /-- Upper-level objective function `F(x, y)`. -/
  upperObj : X × Y → ℝ
  /-- Lower-level objective function `f(x, y)`. -/
  lowerObj : X × Y → ℝ
  /-- Upper-level inequality constraint functions (`G_i(x, y) ≤ 0`). -/
  upperIneq : ιU → X × Y → ℝ
  /-- Lower-level inequality constraint functions (`g_j(x, y) ≤ 0`). -/
  lowerIneq : ιL → X × Y → ℝ

namespace OptimisticProgram

section CoreDefs

variable {X Y ιU ιL : Type*}

/-- The lower-level feasible set `{y | ∀ j, P.lowerIneq j (x, y) ≤ 0}` at upper decision `x`. -/
def lowerFeasibleSet (P : OptimisticProgram X Y ιU ιL) (x : X) : Set Y :=
  {y | ∀ j, P.lowerIneq j (x, y) ≤ 0}

theorem lowerFeasibleSet_def (P : OptimisticProgram X Y ιU ιL) (x : X) :
    P.lowerFeasibleSet x = {y | ∀ j, P.lowerIneq j (x, y) ≤ 0} := rfl

@[simp, grind =]
theorem mem_lowerFeasibleSet_iff (P : OptimisticProgram X Y ιU ιL) {x : X} {y : Y} :
    y ∈ P.lowerFeasibleSet x ↔ ∀ j, P.lowerIneq j (x, y) ≤ 0 := Iff.rfl

/-- The lower-level optimal solution set `S(x) = argmin {f(x, y) | y ∈ F_L(x)}`. -/
def lowerOptSet (P : OptimisticProgram X Y ιU ιL) (x : X) : Set Y :=
  {y ∈ P.lowerFeasibleSet x | ∀ y' ∈ P.lowerFeasibleSet x, P.lowerObj (x, y) ≤ P.lowerObj (x, y')}

theorem lowerOptSet_def (P : OptimisticProgram X Y ιU ιL) (x : X) :
    P.lowerOptSet x = {y ∈ P.lowerFeasibleSet x |
      ∀ y' ∈ P.lowerFeasibleSet x, P.lowerObj (x, y) ≤ P.lowerObj (x, y')} := rfl

@[simp, grind =]
theorem mem_lowerOptSet_iff (P : OptimisticProgram X Y ιU ιL) {x : X} {y : Y} :
    y ∈ P.lowerOptSet x ↔ y ∈ P.lowerFeasibleSet x ∧
      ∀ y' ∈ P.lowerFeasibleSet x, P.lowerObj (x, y) ≤ P.lowerObj (x, y') := Iff.rfl

/-- Every lower-level optimal solution belongs to the lower-level feasible set. -/
theorem lowerOptSet_subset_lowerFeasibleSet (P : OptimisticProgram X Y ιU ιL) (x : X) :
    P.lowerOptSet x ⊆ P.lowerFeasibleSet x := fun _ hy ↦ hy.1

/-- The lower-level optimal value function `v(x) = inf {f(x, y) | y ∈ F_L(x)}`. -/
noncomputable def lowerValueFn (P : OptimisticProgram X Y ιU ιL) (x : X) : ℝ :=
  sInf (P.lowerObj ∘ Prod.mk x '' P.lowerFeasibleSet x)

theorem lowerValueFn_def (P : OptimisticProgram X Y ιU ιL) (x : X) :
    P.lowerValueFn x = sInf (P.lowerObj ∘ Prod.mk x '' P.lowerFeasibleSet x) := rfl

/-- Guarded lower bound: when lower-level objective values on `P.lowerFeasibleSet x` are
bounded below, every lower-feasible `y` satisfies `P.lowerValueFn x ≤ P.lowerObj (x, y)`. -/
theorem lowerValueFn_le_of_mem (P : OptimisticProgram X Y ιU ιL) {x : X} {y : Y}
    (hbdd : BddBelow (P.lowerObj ∘ Prod.mk x '' P.lowerFeasibleSet x))
    (hy : y ∈ P.lowerFeasibleSet x) : P.lowerValueFn x ≤ P.lowerObj (x, y) :=
  csInf_le hbdd ⟨y, hy, rfl⟩

/-- Guarded lower bound on `lowerValueFn` from a uniform lower bound on `P.lowerFeasibleSet x`. -/
theorem le_lowerValueFn_of_forall (P : OptimisticProgram X Y ιU ιL) {x : X} {r : ℝ}
    (hne : (P.lowerFeasibleSet x).Nonempty)
    (h : ∀ y ∈ P.lowerFeasibleSet x, r ≤ P.lowerObj (x, y)) : r ≤ P.lowerValueFn x :=
  le_csInf (hne.image _) (Set.forall_mem_image.2 h)

/-- Existence of a lower-level optimal solution at `x` implies boundedness below at `x`. -/
theorem bddBelow_of_mem_lowerOptSet (P : OptimisticProgram X Y ιU ιL) {x : X} {y : Y}
    (hy : y ∈ P.lowerOptSet x) : BddBelow (P.lowerObj ∘ Prod.mk x '' P.lowerFeasibleSet x) :=
  ⟨P.lowerObj (x, y), Set.forall_mem_image.2 hy.2⟩

/-- At any `y ∈ P.lowerOptSet x`, `P.lowerValueFn x` equals `P.lowerObj (x, y)`. -/
theorem lowerValueFn_eq_of_mem_lowerOptSet (P : OptimisticProgram X Y ιU ιL) {x : X} {y : Y}
    (hy : y ∈ P.lowerOptSet x) : P.lowerValueFn x = P.lowerObj (x, y) :=
  le_antisymm (P.lowerValueFn_le_of_mem (P.bddBelow_of_mem_lowerOptSet hy) hy.1)
    (P.le_lowerValueFn_of_forall ⟨y, hy.1⟩ hy.2)

/-- Guarded characterization of `P.lowerOptSet x` via `P.lowerValueFn x`. -/
theorem mem_lowerOptSet_iff_of_bddBelow (P : OptimisticProgram X Y ιU ιL) {x : X} {y : Y}
    (hbdd : BddBelow (P.lowerObj ∘ Prod.mk x '' P.lowerFeasibleSet x)) :
    y ∈ P.lowerOptSet x ↔ y ∈ P.lowerFeasibleSet x ∧ P.lowerObj (x, y) ≤ P.lowerValueFn x :=
  ⟨fun hy ↦ ⟨hy.1, (P.lowerValueFn_eq_of_mem_lowerOptSet hy).symm.le⟩,
    fun ⟨hy, hle⟩ ↦ ⟨hy, fun _ hy' ↦ hle.trans (P.lowerValueFn_le_of_mem hbdd hy')⟩⟩

/-- The joint upper-and-lower constraint set `{p | G(p) ≤ 0 ∧ g(p) ≤ 0}`. -/
def jointFeasibleSet (P : OptimisticProgram X Y ιU ιL) : Set (X × Y) :=
  {p | (∀ i, P.upperIneq i p ≤ 0) ∧ (∀ j, P.lowerIneq j p ≤ 0)}

theorem jointFeasibleSet_def (P : OptimisticProgram X Y ιU ιL) :
    P.jointFeasibleSet = {p | (∀ i, P.upperIneq i p ≤ 0) ∧ (∀ j, P.lowerIneq j p ≤ 0)} := rfl

@[simp, grind =]
theorem mem_jointFeasibleSet_iff (P : OptimisticProgram X Y ιU ιL) {p : X × Y} :
    p ∈ P.jointFeasibleSet ↔ (∀ i, P.upperIneq i p ≤ 0) ∧ (∀ j, P.lowerIneq j p ≤ 0) := Iff.rfl

/-- The optimistic bilevel feasible set `{p | (∀ i, G_i(p) ≤ 0) ∧ p.2 ∈ P.lowerOptSet p.1}`. -/
def bilevelFeasibleSet (P : OptimisticProgram X Y ιU ιL) : Set (X × Y) :=
  {p | (∀ i, P.upperIneq i p ≤ 0) ∧ p.2 ∈ P.lowerOptSet p.1}

theorem bilevelFeasibleSet_def (P : OptimisticProgram X Y ιU ιL) :
    P.bilevelFeasibleSet = {p | (∀ i, P.upperIneq i p ≤ 0) ∧ p.2 ∈ P.lowerOptSet p.1} := rfl

@[simp, grind =]
theorem mem_bilevelFeasibleSet_iff (P : OptimisticProgram X Y ιU ιL) {p : X × Y} :
    p ∈ P.bilevelFeasibleSet ↔ (∀ i, P.upperIneq i p ≤ 0) ∧ p.2 ∈ P.lowerOptSet p.1 := Iff.rfl

/-- Every bilevel feasible pair satisfies all joint inequality constraints. -/
theorem bilevelFeasibleSet_subset_jointFeasibleSet (P : OptimisticProgram X Y ιU ιL) :
    P.bilevelFeasibleSet ⊆ P.jointFeasibleSet := fun _ hp ↦ ⟨hp.1, hp.2.1⟩

/-- The lower-level value-function (LLVF) feasible set
`{p | G(p) ≤ 0 ∧ g(p) ≤ 0 ∧ f(p) - v(p.1) ≤ 0}`. -/
noncomputable def llvfFeasibleSet (P : OptimisticProgram X Y ιU ιL) : Set (X × Y) :=
  {p | (∀ i, P.upperIneq i p ≤ 0) ∧ (∀ j, P.lowerIneq j p ≤ 0) ∧
    P.lowerObj p - P.lowerValueFn p.1 ≤ 0}

theorem llvfFeasibleSet_def (P : OptimisticProgram X Y ιU ιL) :
    P.llvfFeasibleSet = {p | (∀ i, P.upperIneq i p ≤ 0) ∧ (∀ j, P.lowerIneq j p ≤ 0) ∧
      P.lowerObj p - P.lowerValueFn p.1 ≤ 0} := rfl

@[simp, grind =]
theorem mem_llvfFeasibleSet_iff (P : OptimisticProgram X Y ιU ιL) {p : X × Y} :
    p ∈ P.llvfFeasibleSet ↔ (∀ i, P.upperIneq i p ≤ 0) ∧ (∀ j, P.lowerIneq j p ≤ 0) ∧
      P.lowerObj p - P.lowerValueFn p.1 ≤ 0 := Iff.rfl

/-- Every LLVF feasible pair satisfies all joint inequality constraints. -/
theorem llvfFeasibleSet_subset_jointFeasibleSet (P : OptimisticProgram X Y ιU ιL) :
    P.llvfFeasibleSet ⊆ P.jointFeasibleSet := fun _ hp ↦ ⟨hp.1, hp.2.1⟩

/-- Every bilevel feasible pair belongs to `P.llvfFeasibleSet`. -/
theorem bilevelFeasibleSet_subset_llvfFeasibleSet (P : OptimisticProgram X Y ιU ιL) :
    P.bilevelFeasibleSet ⊆ P.llvfFeasibleSet := fun _ hp ↦
  ⟨hp.1, hp.2.1, sub_nonpos.2 (P.lowerValueFn_eq_of_mem_lowerOptSet hp.2).symm.le⟩

/-- Pointwise equivalence between `bilevelFeasibleSet` and `llvfFeasibleSet` under `BddBelow`. -/
theorem mem_bilevelFeasibleSet_iff_llvf (P : OptimisticProgram X Y ιU ιL) {p : X × Y}
    (hbdd : BddBelow (P.lowerObj ∘ Prod.mk p.1 '' P.lowerFeasibleSet p.1)) :
    p ∈ P.bilevelFeasibleSet ↔ p ∈ P.llvfFeasibleSet :=
  ⟨fun hp ↦ P.bilevelFeasibleSet_subset_llvfFeasibleSet hp, fun hp ↦
    ⟨hp.1, (P.mem_lowerOptSet_iff_of_bddBelow hbdd).2 ⟨hp.2.1, sub_nonpos.1 hp.2.2⟩⟩⟩

/-- Global equality `P.bilevelFeasibleSet = P.llvfFeasibleSet` under `BddBelow` everywhere. -/
theorem bilevelFeasibleSet_eq_llvfFeasibleSet_of_bddBelow (P : OptimisticProgram X Y ιU ιL)
    (hbdd : ∀ x : X, BddBelow (P.lowerObj ∘ Prod.mk x '' P.lowerFeasibleSet x)) :
    P.bilevelFeasibleSet = P.llvfFeasibleSet :=
  Set.ext fun p ↦ P.mem_bilevelFeasibleSet_iff_llvf (hbdd p.1)

/-- Local minimality on `P.bilevelFeasibleSet` and on `P.llvfFeasibleSet` coincide when the
lower-level objective image is bounded below on a neighborhood of `x₀`. -/
theorem isLocalMinOn_bilevelFeasibleSet_iff_llvfFeasibleSet [TopologicalSpace X]
    [TopologicalSpace Y] (P : OptimisticProgram X Y ιU ιL) {x₀ : X} {y₀ : Y}
    (hbdd : ∀ᶠ x in 𝓝 x₀, BddBelow (P.lowerObj ∘ Prod.mk x '' P.lowerFeasibleSet x)) :
    IsLocalMinOn P.upperObj P.bilevelFeasibleSet (x₀, y₀) ↔
      IsLocalMinOn P.upperObj P.llvfFeasibleSet (x₀, y₀) := by
  refine ⟨fun hmin ↦ ?_, fun hmin ↦ hmin.mono P.bilevelFeasibleSet_subset_llvfFeasibleSet⟩
  have hbdd_prod : ∀ᶠ p : X × Y in 𝓝 (x₀, y₀),
      BddBelow (P.lowerObj ∘ Prod.mk p.1 '' P.lowerFeasibleSet p.1) :=
    (continuous_fst.continuousAt (x := (x₀, y₀))).tendsto.eventually hbdd
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
  filter_upwards [hmin, hbdd_prod] with p hp hpb hpllvf
  exact hp ((P.mem_bilevelFeasibleSet_iff_llvf hpb).2 hpllvf)

end CoreDefs

/-! ### 2. Partial Calmness and Ye–Zhu Exact Penalization -/

section PartialCalmness

variable {X Y ιU ιL : Type*}

/-- **Partial calmness (Ye–Zhu 1995)**: `P` is partially calm at `(x₀, y₀)` if there exist a
penalty parameter `lam > 0` and a neighborhood `U` of `((x₀, y₀), 0)` in `(X × Y) × ℝ` such that
every `p = ((x, y), u) ∈ U` satisfying `G(x, y) ≤ 0`, `g(x, y) ≤ 0`, and
`f(x, y) - v(x) - u = 0` obeys `F(x, y) - F(x₀, y₀) + lam * |u| ≥ 0`. -/
def IsPartiallyCalmAt [TopologicalSpace X] [TopologicalSpace Y]
    (P : OptimisticProgram X Y ιU ιL) (x₀ : X) (y₀ : Y) : Prop :=
  ∃ lam > 0, ∃ U ∈ 𝓝 ((x₀, y₀), (0 : ℝ)),
    ∀ p ∈ U, (∀ i, P.upperIneq i p.1 ≤ 0) → (∀ j, P.lowerIneq j p.1 ≤ 0) →
      P.lowerObj p.1 - P.lowerValueFn p.1.1 - p.2 = 0 →
        0 ≤ P.upperObj p.1 - P.upperObj (x₀, y₀) + lam * |p.2|

theorem isPartiallyCalmAt_def [TopologicalSpace X] [TopologicalSpace Y]
    (P : OptimisticProgram X Y ιU ιL) (x₀ : X) (y₀ : Y) :
    P.IsPartiallyCalmAt x₀ y₀ = (∃ lam > 0, ∃ U ∈ 𝓝 ((x₀, y₀), (0 : ℝ)),
      ∀ p ∈ U, (∀ i, P.upperIneq i p.1 ≤ 0) → (∀ j, P.lowerIneq j p.1 ≤ 0) →
        P.lowerObj p.1 - P.lowerValueFn p.1.1 - p.2 = 0 →
          0 ≤ P.upperObj p.1 - P.upperObj (x₀, y₀) + lam * |p.2|) := rfl

theorem isPartiallyCalmAt_iff [TopologicalSpace X] [TopologicalSpace Y]
    (P : OptimisticProgram X Y ιU ιL) (x₀ : X) (y₀ : Y) :
    P.IsPartiallyCalmAt x₀ y₀ ↔ (∃ lam > 0, ∃ U ∈ 𝓝 ((x₀, y₀), (0 : ℝ)),
      ∀ p ∈ U, (∀ i, P.upperIneq i p.1 ≤ 0) → (∀ j, P.lowerIneq j p.1 ≤ 0) →
        P.lowerObj p.1 - P.lowerValueFn p.1.1 - p.2 = 0 →
          0 ≤ P.upperObj p.1 - P.upperObj (x₀, y₀) + lam * |p.2|) := Iff.rfl

/-- Concrete neighborhood characterization of `IsPartiallyCalmAt` eliminating `u`. -/
theorem isPartiallyCalmAt_iff_nhds [TopologicalSpace X] [TopologicalSpace Y]
    (P : OptimisticProgram X Y ιU ιL) (x₀ : X) (y₀ : Y) :
    P.IsPartiallyCalmAt x₀ y₀ ↔
      ∃ lam > 0, ∃ V ∈ 𝓝 (x₀, y₀), ∃ δ > 0,
        ∀ q ∈ V, q ∈ P.jointFeasibleSet → |P.lowerObj q - P.lowerValueFn q.1| < δ →
          0 ≤ P.upperObj q - P.upperObj (x₀, y₀) + lam * |P.lowerObj q - P.lowerValueFn q.1| := by
  constructor
  · rintro ⟨lam, hlam, U, hU, h⟩
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hU
    rcases hU with ⟨V, hV, W, hW, hsub⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hW
    refine ⟨lam, hlam, V, hV, δ, hδ, fun q hqV hqFeas hqδ ↦ ?_⟩
    have hmem : (q, P.lowerObj q - P.lowerValueFn q.1) ∈ U :=
      hsub ⟨hqV, hball (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hqδ)⟩
    exact h _ hmem hqFeas.1 hqFeas.2 (sub_self _)
  · rintro ⟨lam, hlam, V, hV, δ, hδ, h⟩
    refine ⟨lam, hlam, V ×ˢ Metric.ball (0 : ℝ) δ, ?_, fun ⟨q, u⟩ ⟨hqV, hu⟩ hU hL heq ↦ ?_⟩
    · rw [nhds_prod_eq]; exact prod_mem_prod hV (Metric.ball_mem_nhds 0 hδ)
    · have hu_eq : P.lowerObj q - P.lowerValueFn q.1 = u := sub_eq_zero.1 heq
      have hu_lt : |u| < δ := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hu
      rw [← hu_eq] at hu_lt ⊢; exact h q hqV ⟨hU, hL⟩ hu_lt

/-- Metric-ball neighborhood characterization of `IsPartiallyCalmAt`. -/
theorem isPartiallyCalmAt_iff_ball [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (P : OptimisticProgram X Y ιU ιL) (x₀ : X) (y₀ : Y) :
    P.IsPartiallyCalmAt x₀ y₀ ↔
      ∃ lam > 0, ∃ r > 0, ∃ δ > 0,
        ∀ q : X × Y, dist q (x₀, y₀) < r → q ∈ P.jointFeasibleSet →
          |P.lowerObj q - P.lowerValueFn q.1| < δ →
            0 ≤ P.upperObj q - P.upperObj (x₀, y₀) + lam * |P.lowerObj q - P.lowerValueFn q.1| := by
  rw [isPartiallyCalmAt_iff_nhds]
  exact exists_congr fun lam ↦ and_congr_right fun _ ↦
    ⟨fun ⟨V, hV, δ, hδ, h⟩ ↦ let ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hV
        ⟨r, hr, δ, hδ, fun q hq ↦ h q (hball hq)⟩,
      fun ⟨r, hr, δ, hδ, h⟩ ↦ ⟨Metric.ball (x₀, y₀) r, Metric.ball_mem_nhds _ hr, δ, hδ,
        fun q hq ↦ h q hq⟩⟩

/-- Normed-space neighborhood characterization of `IsPartiallyCalmAt`. -/
theorem isPartiallyCalmAt_iff_norm [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (P : OptimisticProgram X Y ιU ιL) (x₀ : X) (y₀ : Y) :
    P.IsPartiallyCalmAt x₀ y₀ ↔
      ∃ lam > 0, ∃ r > 0, ∃ δ > 0,
        ∀ x y, ‖x - x₀‖ < r → ‖y - y₀‖ < r → (x, y) ∈ P.jointFeasibleSet →
          |P.lowerObj (x, y) - P.lowerValueFn x| < δ →
            0 ≤ P.upperObj (x, y) - P.upperObj (x₀, y₀) +
              lam * |P.lowerObj (x, y) - P.lowerValueFn x| := by
  rw [isPartiallyCalmAt_iff_ball]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦
    ⟨fun ⟨r, hr, δ, hδ, h⟩ ↦ ⟨r, hr, δ, hδ, fun x y hx hy ↦ h (x, y) (by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff]; exact ⟨hx, hy⟩)⟩,
      fun ⟨r, hr, δ, hδ, h⟩ ↦ ⟨r, hr, δ, hδ, fun ⟨x, y⟩ hxy ↦ by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff] at hxy; exact h x y hxy.1 hxy.2⟩⟩

/-- The partial penalty objective `F(x, y) + lam * (f(x, y) - v(x))`. -/
noncomputable def partialPenaltyObj (P : OptimisticProgram X Y ιU ιL) (lam : ℝ) (p : X × Y) : ℝ :=
  P.upperObj p + lam * (P.lowerObj p - P.lowerValueFn p.1)

theorem partialPenaltyObj_def (P : OptimisticProgram X Y ιU ιL) (lam : ℝ) :
    P.partialPenaltyObj lam = fun p ↦ P.upperObj p + lam * (P.lowerObj p - P.lowerValueFn p.1) :=
  rfl

@[simp, grind =]
theorem partialPenaltyObj_apply (P : OptimisticProgram X Y ιU ιL) (lam : ℝ) (p : X × Y) :
    P.partialPenaltyObj lam p = P.upperObj p + lam * (P.lowerObj p - P.lowerValueFn p.1) := rfl

/-- Any local minimizer of `P.partialPenaltyObj lam` on `P.jointFeasibleSet` with
`y₀ ∈ P.lowerOptSet x₀` is a local minimizer of `P.upperObj` on `P.bilevelFeasibleSet`. -/
theorem isLocalMinOn_bilevelFeasibleSet_of_isLocalMinOn_partialPenaltyObj
    [TopologicalSpace X] [TopologicalSpace Y] (P : OptimisticProgram X Y ιU ιL)
    {x₀ : X} {y₀ : Y} {lam : ℝ} (hy₀ : y₀ ∈ P.lowerOptSet x₀)
    (hmin : IsLocalMinOn (P.partialPenaltyObj lam) P.jointFeasibleSet (x₀, y₀)) :
    IsLocalMinOn P.upperObj P.bilevelFeasibleSet (x₀, y₀) := by
  have hval₀ := P.lowerValueFn_eq_of_mem_lowerOptSet hy₀
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
  filter_upwards [hmin] with p hp hpb
  have hpj := hp (P.bilevelFeasibleSet_subset_jointFeasibleSet hpb)
  simp only [partialPenaltyObj_apply, hval₀, P.lowerValueFn_eq_of_mem_lowerOptSet hpb.2,
    sub_self, mul_zero, add_zero] at hpj
  exact hpj

/-- Any local minimizer of `P.partialPenaltyObj lam` (`0 ≤ lam`) on `P.jointFeasibleSet` with
`y₀ ∈ P.lowerOptSet x₀` is a local minimizer of `P.upperObj` on `P.llvfFeasibleSet`. -/
theorem isLocalMinOn_llvfFeasibleSet_of_isLocalMinOn_partialPenaltyObj
    [TopologicalSpace X] [TopologicalSpace Y] (P : OptimisticProgram X Y ιU ιL)
    {x₀ : X} {y₀ : Y} {lam : ℝ} (hy₀ : y₀ ∈ P.lowerOptSet x₀) (hlam : 0 ≤ lam)
    (hmin : IsLocalMinOn (P.partialPenaltyObj lam) P.jointFeasibleSet (x₀, y₀)) :
    IsLocalMinOn P.upperObj P.llvfFeasibleSet (x₀, y₀) := by
  have hval₀ := P.lowerValueFn_eq_of_mem_lowerOptSet hy₀
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
  filter_upwards [hmin] with p hp hpllvf
  have hpj := hp (P.llvfFeasibleSet_subset_jointFeasibleSet hpllvf)
  simp only [partialPenaltyObj_apply, hval₀, sub_self, mul_zero, add_zero] at hpj
  linarith [mul_nonpos_of_nonneg_of_nonpos hlam hpllvf.2.2]

/-- Partial calmness implies local optimality on `P.bilevelFeasibleSet`. -/
theorem isLocalMinOn_bilevelFeasibleSet_of_isPartiallyCalmAt
    [TopologicalSpace X] [TopologicalSpace Y] (P : OptimisticProgram X Y ιU ιL)
    {x₀ : X} {y₀ : Y} (hcalm : P.IsPartiallyCalmAt x₀ y₀) :
    IsLocalMinOn P.upperObj P.bilevelFeasibleSet (x₀, y₀) := by
  obtain ⟨lam, -, V, hV, δ, hδ, h⟩ := (P.isPartiallyCalmAt_iff_nhds x₀ y₀).1 hcalm
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  filter_upwards [hV] with p hpV hpb
  have hdiff : P.lowerObj p - P.lowerValueFn p.1 = 0 :=
    sub_eq_zero.2 (P.lowerValueFn_eq_of_mem_lowerOptSet hpb.2).symm
  have h0 := h p hpV (P.bilevelFeasibleSet_subset_jointFeasibleSet hpb) (by simpa [hdiff] using hδ)
  rw [hdiff, abs_zero, mul_zero, add_zero] at h0; linarith

/-- Partial calmness implies local optimality on `P.llvfFeasibleSet` whenever `P.lowerValueFn` is
locally bounded below around `x₀`. -/
theorem isLocalMinOn_llvfFeasibleSet_of_isPartiallyCalmAt
    [TopologicalSpace X] [TopologicalSpace Y] (P : OptimisticProgram X Y ιU ιL)
    {x₀ : X} {y₀ : Y}
    (hbdd : ∀ᶠ x in 𝓝 x₀, BddBelow (P.lowerObj ∘ Prod.mk x '' P.lowerFeasibleSet x))
    (hcalm : P.IsPartiallyCalmAt x₀ y₀) :
    IsLocalMinOn P.upperObj P.llvfFeasibleSet (x₀, y₀) :=
  (P.isLocalMinOn_bilevelFeasibleSet_iff_llvfFeasibleSet hbdd).1
    (P.isLocalMinOn_bilevelFeasibleSet_of_isPartiallyCalmAt hcalm)

/-- **Ye–Zhu exact penalization (sufficiency direction)**: if `P.partialPenaltyObj lam` has a
local minimum at `(x₀, y₀)` on `P.jointFeasibleSet` for some `lam > 0` and `y₀ ∈ P.lowerOptSet x₀`,
then `P` is partially calm at `(x₀, y₀)`. -/
theorem isPartiallyCalmAt_of_isLocalMinOn_partialPenaltyObj
    [TopologicalSpace X] [TopologicalSpace Y] (P : OptimisticProgram X Y ιU ιL)
    {x₀ : X} {y₀ : Y} {lam : ℝ} (hy₀ : y₀ ∈ P.lowerOptSet x₀) (hlam : 0 < lam)
    (hmin : IsLocalMinOn (P.partialPenaltyObj lam) P.jointFeasibleSet (x₀, y₀)) :
    P.IsPartiallyCalmAt x₀ y₀ := by
  have hval₀ := P.lowerValueFn_eq_of_mem_lowerOptSet hy₀
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
  refine ⟨lam, hlam, Set.univ ∩ Prod.fst ⁻¹' {q | q ∈ P.jointFeasibleSet →
      P.partialPenaltyObj lam (x₀, y₀) ≤ P.partialPenaltyObj lam q}, ?_, ?_⟩
  · exact inter_mem univ_mem
      ((continuous_fst.continuousAt (x := ((x₀, y₀), (0 : ℝ)))).tendsto.eventually hmin)
  · rintro ⟨q, u⟩ ⟨-, hq⟩ hU hL heq
    have hqmin := hq ⟨hU, hL⟩
    have hu_eq : P.lowerObj q - P.lowerValueFn q.1 = u := sub_eq_zero.1 heq
    simp only [partialPenaltyObj_apply, hval₀, sub_self, mul_zero, add_zero, hu_eq] at hqmin
    linarith [mul_le_mul_of_nonneg_left (le_abs_self u) hlam.le]

/-- **Ye–Zhu exact penalization (necessity / threshold direction)**: if `P` is partially calm at
`(x₀, y₀)` with `y₀ ∈ P.lowerOptSet x₀`, `P.lowerObj` is locally bounded below on lower-feasible
fibers near `x₀`, and `P.upperObj` is continuous at `(x₀, y₀)`, then there exists `lamBar > 0`
such that `(x₀, y₀)` minimizes `P.partialPenaltyObj lam` locally on `P.jointFeasibleSet` for all
`lam ≥ lamBar`. -/
theorem exists_threshold_isLocalMinOn_of_isPartiallyCalmAt
    [TopologicalSpace X] [TopologicalSpace Y] (P : OptimisticProgram X Y ιU ιL)
    {x₀ : X} {y₀ : Y} (hy₀ : y₀ ∈ P.lowerOptSet x₀)
    (hbdd : ∀ᶠ x in 𝓝 x₀, BddBelow (P.lowerObj ∘ Prod.mk x '' P.lowerFeasibleSet x))
    (hcont : ContinuousAt P.upperObj (x₀, y₀)) (hcalm : P.IsPartiallyCalmAt x₀ y₀) :
    ∃ lamBar > 0, ∀ lam ≥ lamBar,
      IsLocalMinOn (P.partialPenaltyObj lam) P.jointFeasibleSet (x₀, y₀) := by
  obtain ⟨lam₀, hlam₀, V, hV, δ, hδ, hcalm'⟩ := (P.isPartiallyCalmAt_iff_nhds x₀ y₀).1 hcalm
  have hval₀ := P.lowerValueFn_eq_of_mem_lowerOptSet hy₀
  have hbdd_prod : ∀ᶠ q : X × Y in 𝓝 (x₀, y₀),
      BddBelow (P.lowerObj ∘ Prod.mk q.1 '' P.lowerFeasibleSet q.1) :=
    (continuous_fst.continuousAt (x := (x₀, y₀))).tendsto.eventually hbdd
  have hcont_ball : ∀ᶠ q : X × Y in 𝓝 (x₀, y₀), P.upperObj (x₀, y₀) - P.upperObj q ≤ 1 := by
    filter_upwards [hcont.eventually (Metric.ball_mem_nhds (P.upperObj (x₀, y₀)) zero_lt_one)]
      with q hq
    rw [Real.dist_eq, abs_sub_lt_iff] at hq; linarith
  refine ⟨max lam₀ (1 / δ), lt_of_lt_of_le hlam₀ (le_max_left _ _), fun lam hlam ↦ ?_⟩
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  filter_upwards [hV, hbdd_prod, hcont_ball] with q hqV hqbdd hqcont hqFeas
  simp only [partialPenaltyObj_apply, hval₀, sub_self, mul_zero, add_zero]
  have hq_nonneg : 0 ≤ P.lowerObj q - P.lowerValueFn q.1 :=
    sub_nonneg.2 (P.lowerValueFn_le_of_mem hqbdd hqFeas.2)
  have hlam₀_le : lam₀ ≤ lam := (le_max_left _ _).trans hlam
  by_cases hlt : P.lowerObj q - P.lowerValueFn q.1 < δ
  · have hpc := hcalm' q hqV hqFeas (by rwa [abs_of_nonneg hq_nonneg])
    rw [abs_of_nonneg hq_nonneg] at hpc; linarith [mul_le_mul_of_nonneg_right hlam₀_le hq_nonneg]
  · push Not at hlt
    have h1 : 1 ≤ lam * (P.lowerObj q - P.lowerValueFn q.1) := calc
      (1 : ℝ) = (1 / δ) * δ := by field_simp [hδ.ne']
      _ ≤ lam * (P.lowerObj q - P.lowerValueFn q.1) :=
          mul_le_mul ((le_max_right _ _).trans hlam) hlt hδ.le (hlam₀.trans_le hlam₀_le).le
    linarith

/-- **Ye–Zhu exact penalization threshold theorem (1995)**: when `(x₀, y₀) ∈ P.bilevelFeasibleSet`,
`P.lowerObj` is locally bounded below on lower-feasible fibers near `x₀`, and `P.upperObj` is
continuous at `(x₀, y₀)`, `P` is partially calm at `(x₀, y₀)` iff there exists `lamBar > 0`
such that `(x₀, y₀)` minimizes `P.partialPenaltyObj lam` locally on `P.jointFeasibleSet` for
every `lam ≥ lamBar`. -/
theorem isPartiallyCalmAt_iff_exists_threshold_isLocalMinOn
    [TopologicalSpace X] [TopologicalSpace Y] (P : OptimisticProgram X Y ιU ιL)
    {x₀ : X} {y₀ : Y} (hfeas : (x₀, y₀) ∈ P.bilevelFeasibleSet)
    (hbdd : ∀ᶠ x in 𝓝 x₀, BddBelow (P.lowerObj ∘ Prod.mk x '' P.lowerFeasibleSet x))
    (hcont : ContinuousAt P.upperObj (x₀, y₀)) :
    P.IsPartiallyCalmAt x₀ y₀ ↔
      ∃ lamBar > 0, ∀ lam ≥ lamBar,
        IsLocalMinOn (P.partialPenaltyObj lam) P.jointFeasibleSet (x₀, y₀) :=
  ⟨fun hcalm ↦ P.exists_threshold_isLocalMinOn_of_isPartiallyCalmAt hfeas.2 hbdd hcont hcalm,
    fun ⟨lamBar, hlamBar, hmin⟩ ↦
      P.isPartiallyCalmAt_of_isLocalMinOn_partialPenaltyObj hfeas.2 hlamBar (hmin lamBar le_rfl)⟩

end PartialCalmness

/-! ### 3. Bilevel KKT Necessity under Full Convexity, Partial Calmness, and MFCQ -/

section BilevelKKTDefs

variable {X Y ιU ιL : Type*}

/-- Joint convexity of `lowerObj` and every `lowerIneq j` on `Set.univ : Set (X × Y)`. -/
def IsFullyConvex [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    (P : OptimisticProgram X Y ιU ιL) : Prop :=
  ConvexOn ℝ Set.univ P.lowerObj ∧ ∀ j, ConvexOn ℝ Set.univ (P.lowerIneq j)

theorem isFullyConvex_def [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    (P : OptimisticProgram X Y ιU ιL) :
    P.IsFullyConvex =
      (ConvexOn ℝ Set.univ P.lowerObj ∧ ∀ j, ConvexOn ℝ Set.univ (P.lowerIneq j)) := rfl

@[simp, grind =]
theorem isFullyConvex_iff [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    (P : OptimisticProgram X Y ιU ιL) :
    P.IsFullyConvex ↔
      ConvexOn ℝ Set.univ P.lowerObj ∧ ∀ j, ConvexOn ℝ Set.univ (P.lowerIneq j) := Iff.rfl

/-- Lower-level MFCQ (`HasLowerMFCQ`) at `(x₀, y₀)`. -/
def HasLowerMFCQ [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : OptimisticProgram X Y ιU ιL) (x₀ : X) (y₀ : Y) : Prop :=
  ∃ d : Y, ∀ j, P.lowerIneq j (x₀, y₀) = 0 →
    fderiv ℝ (fun y ↦ P.lowerIneq j (x₀, y)) y₀ d < 0

theorem hasLowerMFCQ_def [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : OptimisticProgram X Y ιU ιL) (x₀ : X) (y₀ : Y) :
    P.HasLowerMFCQ x₀ y₀ = (∃ d : Y, ∀ j, P.lowerIneq j (x₀, y₀) = 0 →
      fderiv ℝ (fun y ↦ P.lowerIneq j (x₀, y)) y₀ d < 0) := rfl

@[simp, grind =]
theorem hasLowerMFCQ_iff [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : OptimisticProgram X Y ιU ιL) (x₀ : X) (y₀ : Y) :
    P.HasLowerMFCQ x₀ y₀ ↔ ∃ d : Y, ∀ j, P.lowerIneq j (x₀, y₀) = 0 →
      fderiv ℝ (fun y ↦ P.lowerIneq j (x₀, y)) y₀ d < 0 := Iff.rfl

/-- Gradient characterization of `HasLowerMFCQ` on a complete real inner product space `Y`. -/
theorem hasLowerMFCQ_iff_gradient [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (P : OptimisticProgram X Y ιU ιL) (x₀ : X) (y₀ : Y) :
    P.HasLowerMFCQ x₀ y₀ ↔
      ∃ d : Y, ∀ j, P.lowerIneq j (x₀, y₀) = 0 →
        ⟪∇ (fun y ↦ P.lowerIneq j (x₀, y)) y₀, d⟫_ℝ < 0 := by
  simp only [hasLowerMFCQ_iff, gradient, InnerProductSpace.toDual_symm_apply]

/-- Joint upper-level MFCQ (`HasUpperMFCQ`) at `(x₀, y₀)`. -/
def HasUpperMFCQ [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] (P : OptimisticProgram X Y ιU ιL) (x₀ : X) (y₀ : Y) : Prop :=
  ∃ d : X × Y,
    (∀ j, P.lowerIneq j (x₀, y₀) = 0 → fderiv ℝ (P.lowerIneq j) (x₀, y₀) d < 0) ∧
    (∀ i, P.upperIneq i (x₀, y₀) = 0 → fderiv ℝ (P.upperIneq i) (x₀, y₀) d < 0)

theorem hasUpperMFCQ_def [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] (P : OptimisticProgram X Y ιU ιL) (x₀ : X) (y₀ : Y) :
    P.HasUpperMFCQ x₀ y₀ = (∃ d : X × Y,
      (∀ j, P.lowerIneq j (x₀, y₀) = 0 → fderiv ℝ (P.lowerIneq j) (x₀, y₀) d < 0) ∧
      (∀ i, P.upperIneq i (x₀, y₀) = 0 → fderiv ℝ (P.upperIneq i) (x₀, y₀) d < 0)) := rfl

@[simp, grind =]
theorem hasUpperMFCQ_iff [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] (P : OptimisticProgram X Y ιU ιL) (x₀ : X) (y₀ : Y) :
    P.HasUpperMFCQ x₀ y₀ ↔ ∃ d : X × Y,
      (∀ j, P.lowerIneq j (x₀, y₀) = 0 → fderiv ℝ (P.lowerIneq j) (x₀, y₀) d < 0) ∧
      (∀ i, P.upperIneq i (x₀, y₀) = 0 → fderiv ℝ (P.upperIneq i) (x₀, y₀) d < 0) := Iff.rfl

private lemma fderiv_prod_split {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {φ : X × Y → ℝ} {x₀ : X} {y₀ : Y}
    (hφ : DifferentiableAt ℝ φ (x₀, y₀)) (dx : X) (dy : Y) :
    fderiv ℝ φ (x₀, y₀) (dx, dy) =
      fderiv ℝ (fun x ↦ φ (x, y₀)) x₀ dx + fderiv ℝ (fun y ↦ φ (x₀, y)) y₀ dy := by
  have hx := (hφ.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) x₀ y₀)).fderiv
  have hy := (hφ.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right (𝕜 := ℝ) x₀ y₀)).fderiv
  change _ = fderiv ℝ (φ ∘ fun e ↦ (e, y₀)) x₀ dx + fderiv ℝ (φ ∘ Prod.mk x₀) y₀ dy
  rw [hx, hy]
  change _ = fderiv ℝ φ (x₀, y₀) (dx, 0) + fderiv ℝ φ (x₀, y₀) (0, dy)
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- Partial-gradient characterization of `HasUpperMFCQ` on complete real inner product spaces. -/
theorem hasUpperMFCQ_iff_gradient [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (P : OptimisticProgram X Y ιU ιL) {x₀ : X} {y₀ : Y}
    (hU : ∀ i, DifferentiableAt ℝ (P.upperIneq i) (x₀, y₀))
    (hL : ∀ j, DifferentiableAt ℝ (P.lowerIneq j) (x₀, y₀)) :
    P.HasUpperMFCQ x₀ y₀ ↔
      ∃ (dx : X) (dy : Y),
        (∀ j, P.lowerIneq j (x₀, y₀) = 0 →
          ⟪∇ (fun x ↦ P.lowerIneq j (x, y₀)) x₀, dx⟫_ℝ +
            ⟪∇ (fun y ↦ P.lowerIneq j (x₀, y)) y₀, dy⟫_ℝ < 0) ∧
        (∀ i, P.upperIneq i (x₀, y₀) = 0 →
          ⟪∇ (fun x ↦ P.upperIneq i (x, y₀)) x₀, dx⟫_ℝ +
            ⟪∇ (fun y ↦ P.upperIneq i (x₀, y)) y₀, dy⟫_ℝ < 0) := by
  rw [hasUpperMFCQ_iff]
  exact ⟨fun ⟨⟨dx, dy⟩, hdL, hdU⟩ ↦ ⟨dx, dy,
      fun j hj ↦ by simpa [gradient, fderiv_prod_split (hL j) dx dy] using hdL j hj,
      fun i hi ↦ by simpa [gradient, fderiv_prod_split (hU i) dx dy] using hdU i hi⟩,
    fun ⟨dx, dy, hdL, hdU⟩ ↦ ⟨(dx, dy),
      fun j hj ↦ by simpa [gradient, fderiv_prod_split (hL j) dx dy] using hdL j hj,
      fun i hi ↦ by simpa [gradient, fderiv_prod_split (hU i) dx dy] using hdU i hi⟩⟩

/-- Bilevel KKT conditions at `(x₀, y₀)` with exact penalty parameter `lam > 0`, upper
multipliers `v ≥ 0`, lower-in-upper multipliers `u ≥ 0`, and lower-level KKT multipliers `w ≥ 0`. -/
def IsBilevelKKT [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] [Fintype ιU] [Fintype ιL] (P : OptimisticProgram X Y ιU ιL)
    (x₀ : X) (y₀ : Y) (lam : ℝ) (v : ιU → ℝ) (u w : ιL → ℝ) : Prop :=
  (x₀, y₀) ∈ P.bilevelFeasibleSet ∧ 0 < lam ∧
    (∀ i, 0 ≤ v i) ∧ (∀ i, v i * P.upperIneq i (x₀, y₀) = 0) ∧
    (∀ j, 0 ≤ u j) ∧ (∀ j, u j * P.lowerIneq j (x₀, y₀) = 0) ∧
    (∀ j, 0 ≤ w j) ∧ (∀ j, w j * P.lowerIneq j (x₀, y₀) = 0) ∧
    fderiv ℝ (fun y ↦ P.lowerObj (x₀, y)) y₀ +
      ∑ j, w j • fderiv ℝ (fun y ↦ P.lowerIneq j (x₀, y)) y₀ = 0 ∧
    fderiv ℝ P.upperObj (x₀, y₀) +
      ∑ j, (u j - lam * w j) • fderiv ℝ (P.lowerIneq j) (x₀, y₀) +
      ∑ i, v i • fderiv ℝ (P.upperIneq i) (x₀, y₀) = 0

theorem isBilevelKKT_def [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] [Fintype ιU] [Fintype ιL] (P : OptimisticProgram X Y ιU ιL)
    (x₀ : X) (y₀ : Y) (lam : ℝ) (v : ιU → ℝ) (u w : ιL → ℝ) :
    P.IsBilevelKKT x₀ y₀ lam v u w = ((x₀, y₀) ∈ P.bilevelFeasibleSet ∧ 0 < lam ∧
      (∀ i, 0 ≤ v i) ∧ (∀ i, v i * P.upperIneq i (x₀, y₀) = 0) ∧
      (∀ j, 0 ≤ u j) ∧ (∀ j, u j * P.lowerIneq j (x₀, y₀) = 0) ∧
      (∀ j, 0 ≤ w j) ∧ (∀ j, w j * P.lowerIneq j (x₀, y₀) = 0) ∧
      fderiv ℝ (fun y ↦ P.lowerObj (x₀, y)) y₀ +
        ∑ j, w j • fderiv ℝ (fun y ↦ P.lowerIneq j (x₀, y)) y₀ = 0 ∧
      fderiv ℝ P.upperObj (x₀, y₀) +
        ∑ j, (u j - lam * w j) • fderiv ℝ (P.lowerIneq j) (x₀, y₀) +
        ∑ i, v i • fderiv ℝ (P.upperIneq i) (x₀, y₀) = 0) := rfl

@[simp, grind =]
theorem isBilevelKKT_iff [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] [Fintype ιU] [Fintype ιL] (P : OptimisticProgram X Y ιU ιL)
    (x₀ : X) (y₀ : Y) (lam : ℝ) (v : ιU → ℝ) (u w : ιL → ℝ) :
    P.IsBilevelKKT x₀ y₀ lam v u w ↔ ((x₀, y₀) ∈ P.bilevelFeasibleSet ∧ 0 < lam ∧
      (∀ i, 0 ≤ v i) ∧ (∀ i, v i * P.upperIneq i (x₀, y₀) = 0) ∧
      (∀ j, 0 ≤ u j) ∧ (∀ j, u j * P.lowerIneq j (x₀, y₀) = 0) ∧
      (∀ j, 0 ≤ w j) ∧ (∀ j, w j * P.lowerIneq j (x₀, y₀) = 0) ∧
      fderiv ℝ (fun y ↦ P.lowerObj (x₀, y)) y₀ +
        ∑ j, w j • fderiv ℝ (fun y ↦ P.lowerIneq j (x₀, y)) y₀ = 0 ∧
      fderiv ℝ P.upperObj (x₀, y₀) +
        ∑ j, (u j - lam * w j) • fderiv ℝ (P.lowerIneq j) (x₀, y₀) +
        ∑ i, v i • fderiv ℝ (P.upperIneq i) (x₀, y₀) = 0) := Iff.rfl

private lemma dual_eq_zero_iff_partial_gradients [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {L : StrongDual ℝ (X × Y)} :
    L = 0 ↔
      (InnerProductSpace.toDual ℝ X).symm (L.comp (ContinuousLinearMap.inl ℝ X Y)) = 0 ∧
      (InnerProductSpace.toDual ℝ Y).symm (L.comp (ContinuousLinearMap.inr ℝ X Y)) = 0 := by
  refine ⟨fun h ↦ by simp [h], fun ⟨hx, hy⟩ ↦ ?_⟩
  have hx' : L.comp (ContinuousLinearMap.inl ℝ X Y) = 0 :=
    (InnerProductSpace.toDual ℝ X).symm.injective (by simpa using hx)
  have hy' : L.comp (ContinuousLinearMap.inr ℝ X Y) = 0 :=
    (InnerProductSpace.toDual ℝ Y).symm.injective (by simpa using hy)
  refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_
  have hsum : (dx, dy) = (dx, 0) + (0, dy) := by simp
  rw [hsum, map_add]
  have h1 : L (dx, 0) = 0 := DFunLike.congr_fun hx' dx
  have h2 : L (0, dy) = 0 := DFunLike.congr_fun hy' dy
  simp [h1, h2]

private lemma clm_sum_comp {α β γ κ : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] [NormedAddCommGroup γ] [NormedSpace ℝ γ]
    (f : κ → β →L[ℝ] γ) (g : α →L[ℝ] β) (s : Finset κ) :
    (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g := by
  ext x; simp

/-- Partial-gradient characterization of `IsBilevelKKT` on complete real inner product spaces. -/
theorem isBilevelKKT_iff_gradient [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [Fintype ιU] [Fintype ιL]
    (P : OptimisticProgram X Y ιU ιL) {x₀ : X} {y₀ : Y}
    (hF : DifferentiableAt ℝ P.upperObj (x₀, y₀))
    (hG : ∀ i, DifferentiableAt ℝ (P.upperIneq i) (x₀, y₀))
    (hg : ∀ j, DifferentiableAt ℝ (P.lowerIneq j) (x₀, y₀))
    (lam : ℝ) (v : ιU → ℝ) (u w : ιL → ℝ) :
    P.IsBilevelKKT x₀ y₀ lam v u w ↔
      (x₀, y₀) ∈ P.bilevelFeasibleSet ∧ 0 < lam ∧
        (∀ i, 0 ≤ v i) ∧ (∀ i, v i * P.upperIneq i (x₀, y₀) = 0) ∧
        (∀ j, 0 ≤ u j) ∧ (∀ j, u j * P.lowerIneq j (x₀, y₀) = 0) ∧
        (∀ j, 0 ≤ w j) ∧ (∀ j, w j * P.lowerIneq j (x₀, y₀) = 0) ∧
        (∇ (fun y ↦ P.lowerObj (x₀, y)) y₀ +
          ∑ j, w j • ∇ (fun y ↦ P.lowerIneq j (x₀, y)) y₀ = 0) ∧
        (∇ (fun x ↦ P.upperObj (x, y₀)) x₀ +
          ∑ j, (u j - lam * w j) • ∇ (fun x ↦ P.lowerIneq j (x, y₀)) x₀ +
          ∑ i, v i • ∇ (fun x ↦ P.upperIneq i (x, y₀)) x₀ = 0) ∧
        (∇ (fun y ↦ P.upperObj (x₀, y)) y₀ +
          ∑ j, (u j - lam * w j) • ∇ (fun y ↦ P.lowerIneq j (x₀, y)) y₀ +
          ∑ i, v i • ∇ (fun y ↦ P.upperIneq i (x₀, y)) y₀ = 0) := by
  have hcomp_in : ∀ {φ : X × Y → ℝ}, DifferentiableAt ℝ φ (x₀, y₀) →
      (fderiv ℝ φ (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ X Y) =
        fderiv ℝ (fun x ↦ φ (x, y₀)) x₀ ∧
      (fderiv ℝ φ (x₀, y₀)).comp (ContinuousLinearMap.inr ℝ X Y) =
        fderiv ℝ (fun y ↦ φ (x₀, y)) y₀ := fun hφ ↦
    ⟨(hφ.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_left x₀ y₀)).fderiv.symm,
      (hφ.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right x₀ y₀)).fderiv.symm⟩
  have hlow_iff :
      fderiv ℝ (fun y ↦ P.lowerObj (x₀, y)) y₀ +
        ∑ j, w j • fderiv ℝ (fun y ↦ P.lowerIneq j (x₀, y)) y₀ = 0 ↔
      ∇ (fun y ↦ P.lowerObj (x₀, y)) y₀ +
        ∑ j, w j • ∇ (fun y ↦ P.lowerIneq j (x₀, y)) y₀ = 0 := by
    rw [← map_eq_zero_iff (InnerProductSpace.toDual ℝ Y).symm
      (InnerProductSpace.toDual ℝ Y).symm.injective]
    simp [gradient]
  have hup_iff :
      fderiv ℝ P.upperObj (x₀, y₀) +
        ∑ j, (u j - lam * w j) • fderiv ℝ (P.lowerIneq j) (x₀, y₀) +
        ∑ i, v i • fderiv ℝ (P.upperIneq i) (x₀, y₀) = 0 ↔
      (∇ (fun x ↦ P.upperObj (x, y₀)) x₀ +
        ∑ j, (u j - lam * w j) • ∇ (fun x ↦ P.lowerIneq j (x, y₀)) x₀ +
        ∑ i, v i • ∇ (fun x ↦ P.upperIneq i (x, y₀)) x₀ = 0) ∧
      (∇ (fun y ↦ P.upperObj (x₀, y)) y₀ +
        ∑ j, (u j - lam * w j) • ∇ (fun y ↦ P.lowerIneq j (x₀, y)) y₀ +
        ∑ i, v i • ∇ (fun y ↦ P.upperIneq i (x₀, y)) y₀ = 0) := by
    rw [dual_eq_zero_iff_partial_gradients]
    simp only [ContinuousLinearMap.add_comp, clm_sum_comp, ContinuousLinearMap.smul_comp,
      (hcomp_in hF).1, (hcomp_in hF).2, fun j ↦ (hcomp_in (hg j)).1, fun j ↦ (hcomp_in (hg j)).2,
      fun i ↦ (hcomp_in (hG i)).1, fun i ↦ (hcomp_in (hG i)).2, map_add, map_sum, map_smul,
      gradient]
  rw [isBilevelKKT_iff, hlow_iff, hup_iff]

end BilevelKKTDefs

section LowerKKTHelper

variable {X Y ιU ιL : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [Fintype ιL]

private lemma convexOn_nonneg_sum_add {E κ : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype κ] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) {g : κ → E → ℝ} (hg : ∀ k, ConvexOn ℝ Set.univ (g k)) :
    ConvexOn ℝ Set.univ (fun z ↦ f z + ∑ k, w k * g k z) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  have h1 := hf.2 (mem_univ p) (mem_univ q) ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  have hsum : ∑ k, w k * g k (a • p + b • q) ≤
      a * (∑ k, w k * g k p) + b * (∑ k, w k * g k q) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := (hg k).2 (mem_univ p) (mem_univ q) ha hb hab
    simp only [smul_eq_mul] at hk; nlinarith [hw k]
  linarith

/-- Under full convexity and lower MFCQ at `y₀ ∈ P.lowerOptSet x₀`, lower-level KKT multipliers
`w ≥ 0` exist and automatically yield a supporting hyperplane lower bound for `P.lowerValueFn`
and global boundedness below of every lower-feasible fiber. -/
theorem exists_lowerKKT_and_valueFn_bound_of_isFullyConvex
    (P : OptimisticProgram X Y ιU ιL) {x₀ : X} {y₀ : Y} (hy₀ : y₀ ∈ P.lowerOptSet x₀)
    (hconv : P.IsFullyConvex) (hf : DifferentiableAt ℝ P.lowerObj (x₀, y₀))
    (hg : ∀ j, DifferentiableAt ℝ (P.lowerIneq j) (x₀, y₀))
    (hlmfcq : P.HasLowerMFCQ x₀ y₀) :
    ∃ w : ιL → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ j, w j * P.lowerIneq j (x₀, y₀) = 0) ∧
      (fderiv ℝ (fun y ↦ P.lowerObj (x₀, y)) y₀ +
        ∑ j, w j • fderiv ℝ (fun y ↦ P.lowerIneq j (x₀, y)) y₀ = 0) ∧
      (∀ dy : Y, (fderiv ℝ P.lowerObj (x₀, y₀) +
        ∑ j, w j • fderiv ℝ (P.lowerIneq j) (x₀, y₀)) (0, dy) = 0) ∧
      (∀ x : X, BddBelow (P.lowerObj ∘ Prod.mk x '' P.lowerFeasibleSet x)) ∧
      (∀ x : X, ∀ y ∈ P.lowerFeasibleSet x, P.lowerObj (x₀, y₀) +
        (fderiv ℝ P.lowerObj (x₀, y₀) + ∑ j, w j • fderiv ℝ (P.lowerIneq j) (x₀, y₀))
          (x - x₀, 0) ≤ P.lowerValueFn x) := by
  let PL : Optimization.NonlinearProgram Y Empty ιL :=
    ⟨fun y ↦ P.lowerObj (x₀, y), Empty.elim, fun j y ↦ -P.lowerIneq j (x₀, y)⟩
  have hPL_feas : PL.IsFeasible y₀ := ⟨fun i ↦ Empty.elim i, fun j ↦ neg_nonneg.2 (hy₀.1 j)⟩
  have hPL_min : IsLocalMinOn PL.obj PL.feasibleSet y₀ := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    exact Filter.Eventually.of_forall fun y hy ↦ hy₀.2 y fun j ↦ neg_nonneg.1 (hy.2 j)
  have hf_y : DifferentiableAt ℝ (fun y ↦ P.lowerObj (x₀, y)) y₀ :=
    hf.comp y₀ (hasFDerivAt_prodMk_right x₀ y₀).differentiableAt
  have hg_y : ∀ j, DifferentiableAt ℝ (fun y ↦ P.lowerIneq j (x₀, y)) y₀ := fun j ↦
    (hg j).comp y₀ (hasFDerivAt_prodMk_right x₀ y₀).differentiableAt
  have hPL_mfcq : PL.HasMFCQ y₀ := by
    obtain ⟨d, hd⟩ := hlmfcq
    refine ⟨linearIndependent_empty_type, d, fun i ↦ Empty.elim i, fun j hj ↦ ?_⟩
    dsimp only [PL]; change 0 < fderiv ℝ (fun y ↦ -P.lowerIneq j (x₀, y)) y₀ d
    rw [(hg_y j).hasFDerivAt.fun_neg.fderiv, neg_apply, neg_pos]
    exact hd j (by simpa [PL] using hj)
  obtain ⟨_, w, _, hw_nn, hw_comp, hw_stat⟩ := PL.exists_isKKTPoint_of_isLocalMinOn_hasMFCQ
    hPL_feas hPL_min hf_y (fun i ↦ Empty.elim i) (fun j ↦ (hg_y j).neg) hPL_mfcq
  have hw_comp' : ∀ j, w j * P.lowerIneq j (x₀, y₀) = 0 := fun j ↦ by
    have := hw_comp j; simp only [PL, mul_neg, neg_eq_zero] at this; exact this
  have hw_stat' : fderiv ℝ (fun y ↦ P.lowerObj (x₀, y)) y₀ +
      ∑ j, w j • fderiv ℝ (fun y ↦ P.lowerIneq j (x₀, y)) y₀ = 0 := by
    simp only [PL, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hw_stat
    have hsum : (∑ j : ιL, w j • fderiv ℝ (fun y ↦ -P.lowerIneq j (x₀, y)) y₀) =
        -∑ j : ιL, w j • fderiv ℝ (fun y ↦ P.lowerIneq j (x₀, y)) y₀ := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [(hg_y j).hasFDerivAt.fun_neg.fderiv, smul_neg]
    rwa [hsum, sub_neg_eq_add] at hw_stat
  let Φ : X × Y → ℝ := fun p ↦ P.lowerObj p + ∑ j, w j * P.lowerIneq j p
  let L : StrongDual ℝ (X × Y) :=
    fderiv ℝ P.lowerObj (x₀, y₀) + ∑ j, w j • fderiv ℝ (P.lowerIneq j) (x₀, y₀)
  have hΦ_fderiv : HasFDerivAt Φ L (x₀, y₀) :=
    hf.hasFDerivAt.add (HasFDerivAt.fun_sum fun j _ ↦ (hg j).hasFDerivAt.const_mul (w j))
  have hL_y_zero : ∀ dy : Y, L (0, dy) = 0 := fun dy ↦ by
    have h1 := hΦ_fderiv.comp y₀ (hasFDerivAt_prodMk_right x₀ y₀)
    have h2 : HasFDerivAt (fun y ↦ Φ (x₀, y))
        (fderiv ℝ (fun y ↦ P.lowerObj (x₀, y)) y₀ +
          ∑ j, w j • fderiv ℝ (fun y ↦ P.lowerIneq j (x₀, y)) y₀) y₀ :=
      (hf_y.hasFDerivAt).add (HasFDerivAt.fun_sum fun j _ ↦ (hg_y j).hasFDerivAt.const_mul (w j))
    have heq := h1.unique h2
    rw [hw_stat'] at heq; exact DFunLike.congr_fun heq dy
  have hpt_bound : ∀ x : X, ∀ y' ∈ P.lowerFeasibleSet x,
      P.lowerObj (x₀, y₀) + L (x - x₀, 0) ≤ P.lowerObj (x, y') := fun x y' hy' ↦ by
    have hsupp := (convexOn_nonneg_sum_add hconv.1 hw_nn hconv.2).add_apply_sub_le_of_hasFDerivAt
      (mem_univ (x₀, y₀)) hΦ_fderiv (mem_univ (x, y'))
    have hΦ₀ : P.lowerObj (x₀, y₀) + ∑ j, w j * P.lowerIneq j (x₀, y₀) = P.lowerObj (x₀, y₀) := by
      simp [Finset.sum_eq_zero fun j _ ↦ hw_comp' j]
    have hΦp : P.lowerObj (x, y') + ∑ j, w j * P.lowerIneq j (x, y') ≤ P.lowerObj (x, y') := by
      have hnonpos : ∑ j, w j * P.lowerIneq j (x, y') ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw_nn j) (hy' j)
      linarith
    have hL_split : L ((x, y') - (x₀, y₀)) = L (x - x₀, 0) := by
      have hvec : (x, y') - (x₀, y₀) = (x - x₀, 0) + (0, y' - y₀) := by ext <;> simp
      rw [hvec, map_add, hL_y_zero (y' - y₀), add_zero]
    rw [hΦ₀, hL_split] at hsupp; linarith
  exact ⟨w, hw_nn, hw_comp', hw_stat', hL_y_zero,
    fun x ↦ ⟨P.lowerObj (x₀, y₀) + L (x - x₀, 0), Set.forall_mem_image.2 (hpt_bound x)⟩,
    fun x y hy ↦ P.le_lowerValueFn_of_forall ⟨y, hy⟩ (hpt_bound x)⟩

end LowerKKTHelper

section BilevelKKTTheorem

variable {X Y ιU ιL : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [Fintype ιU] [Fintype ιL]

/-- **Bilevel KKT necessity from exact penalty local optimality**: if `(x₀, y₀)` is a local
minimizer of `P.partialPenaltyObj lam` (`lam > 0`) on `P.jointFeasibleSet` with
`(x₀, y₀) ∈ P.bilevelFeasibleSet`, full convexity, differentiability at `(x₀, y₀)`, lower MFCQ,
and joint upper MFCQ, then there exist multipliers `(v, u, w)` satisfying `P.IsBilevelKKT`. -/
theorem exists_bilevelKKT_of_isLocalMinOn_partialPenaltyObj
    (P : OptimisticProgram X Y ιU ιL) {x₀ : X} {y₀ : Y} {lam : ℝ}
    (hfeas : (x₀, y₀) ∈ P.bilevelFeasibleSet) (hlam : 0 < lam)
    (hmin : IsLocalMinOn (P.partialPenaltyObj lam) P.jointFeasibleSet (x₀, y₀))
    (hconv : P.IsFullyConvex) (hF : DifferentiableAt ℝ P.upperObj (x₀, y₀))
    (hf : DifferentiableAt ℝ P.lowerObj (x₀, y₀))
    (hG : ∀ i, DifferentiableAt ℝ (P.upperIneq i) (x₀, y₀))
    (hg : ∀ j, DifferentiableAt ℝ (P.lowerIneq j) (x₀, y₀))
    (hlmfcq : P.HasLowerMFCQ x₀ y₀) (humfcq : P.HasUpperMFCQ x₀ y₀) :
    ∃ (v : ιU → ℝ) (u w : ιL → ℝ), P.IsBilevelKKT x₀ y₀ lam v u w := by
  obtain ⟨w, hw_nn, hw_comp, hw_stat, hLy0, _, hval_bound⟩ :=
    P.exists_lowerKKT_and_valueFn_bound_of_isFullyConvex hfeas.2 hconv hf hg hlmfcq
  let L : StrongDual ℝ (X × Y) :=
    fderiv ℝ P.lowerObj (x₀, y₀) + ∑ j, w j • fderiv ℝ (P.lowerIneq j) (x₀, y₀)
  let Lx : StrongDual ℝ X := L.comp (ContinuousLinearMap.inl ℝ X Y)
  have hL_eq : Lx.comp (ContinuousLinearMap.fst ℝ X Y) = L := by
    refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_
    have hvec : (dx, dy) = (dx, 0) + (0, dy) := by ext <;> simp
    change L (dx, 0) = L (dx, dy); rw [hvec, map_add, hLy0 dy, add_zero]
  let ψ : X × Y → ℝ :=
    fun p ↦ P.upperObj p + lam * (P.lowerObj p - P.lowerObj (x₀, y₀) - Lx (p.1 - x₀))
  have hψ_min : IsLocalMinOn ψ P.jointFeasibleSet (x₀, y₀) := by
    have hval₀ := P.lowerValueFn_eq_of_mem_lowerOptSet hfeas.2
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
    filter_upwards [hmin] with p hp hpFeas
    have hpen := hp hpFeas
    have hψ0 : ψ (x₀, y₀) = P.partialPenaltyObj lam (x₀, y₀) := by simp [ψ, hval₀]
    have hpen_le : P.partialPenaltyObj lam p ≤ ψ p := by
      simp only [partialPenaltyObj_apply, ψ]
      have hle : P.lowerObj (x₀, y₀) + Lx (p.1 - x₀) ≤ P.lowerValueFn p.1 :=
        hval_bound p.1 p.2 hpFeas.2
      nlinarith [hlam.le]
    linarith
  let PU : Optimization.NonlinearProgram (X × Y) Empty (ιU ⊕ ιL) :=
    ⟨ψ, Empty.elim, Sum.elim (fun i p ↦ -P.upperIneq i p) (fun j p ↦ -P.lowerIneq j p)⟩
  have hPU_feas : PU.IsFeasible (x₀, y₀) := ⟨fun i ↦ Empty.elim i, fun k ↦ by
    cases k with
    | inl i => exact neg_nonneg.2 (hfeas.1 i)
    | inr j => exact neg_nonneg.2 (hfeas.2.1 j)⟩
  have hPU_min : IsLocalMinOn PU.obj PU.feasibleSet (x₀, y₀) := by
    rwa [show PU.feasibleSet = P.jointFeasibleSet by
      ext p; simp [PU, Optimization.NonlinearProgram.feasibleSet_def,
        Optimization.NonlinearProgram.isFeasible_iff, Sum.forall, jointFeasibleSet_def]]
  have hψ_fderiv : HasFDerivAt ψ
      (fderiv ℝ P.upperObj (x₀, y₀) +
        lam • (fderiv ℝ P.lowerObj (x₀, y₀) - Lx.comp (ContinuousLinearMap.fst ℝ X Y))) (x₀, y₀) :=
    hF.hasFDerivAt.add (((hf.hasFDerivAt.sub_const _).sub
      (Lx.hasFDerivAt.comp (x₀, y₀) ((hasFDerivAt_fst).sub_const x₀))).const_smul lam)
  have hPU_mfcq : PU.HasMFCQ (x₀, y₀) := by
    obtain ⟨d, hdL, hdU⟩ := humfcq
    refine ⟨linearIndependent_empty_type, d, fun i ↦ Empty.elim i, fun k hk ↦ ?_⟩
    cases k with
    | inl i =>
      dsimp only [PU, Sum.elim_inl]; change 0 < fderiv ℝ (fun p ↦ -P.upperIneq i p) (x₀, y₀) d
      rw [(hG i).hasFDerivAt.fun_neg.fderiv, neg_apply, neg_pos]
      exact hdU i (by simpa [PU] using hk)
    | inr j =>
      dsimp only [PU, Sum.elim_inr]; change 0 < fderiv ℝ (fun p ↦ -P.lowerIneq j p) (x₀, y₀) d
      rw [(hg j).hasFDerivAt.fun_neg.fderiv, neg_apply, neg_pos]
      exact hdL j (by simpa [PU] using hk)
  obtain ⟨_, mul, _, hmul_nn, hmul_comp, hmul_stat⟩ :=
    PU.exists_isKKTPoint_of_isLocalMinOn_hasMFCQ hPU_feas hPU_min hψ_fderiv.differentiableAt
      (fun i ↦ Empty.elim i)
      (fun k ↦ by cases k with | inl i => exact (hG i).neg | inr j => exact (hg j).neg) hPU_mfcq
  let v : ιU → ℝ := fun i ↦ mul (Sum.inl i)
  let u : ιL → ℝ := fun j ↦ mul (Sum.inr j)
  refine ⟨v, u, w, hfeas, hlam, fun i ↦ hmul_nn (Sum.inl i), fun i ↦ ?_,
    fun j ↦ hmul_nn (Sum.inr j), fun j ↦ ?_, hw_nn, hw_comp, hw_stat, ?_⟩
  · have := hmul_comp (Sum.inl i); simpa [PU] using this
  · have := hmul_comp (Sum.inr j); simpa [PU] using this
  simp only [PU, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr] at hmul_stat
  have hsumU : (∑ i : ιU, v i • fderiv ℝ (fun p ↦ -P.upperIneq i p) (x₀, y₀)) =
      -∑ i : ιU, v i • fderiv ℝ (P.upperIneq i) (x₀, y₀) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(hG i).hasFDerivAt.fun_neg.fderiv, smul_neg]
  have hsumL : (∑ j : ιL, u j • fderiv ℝ (fun p ↦ -P.lowerIneq j p) (x₀, y₀)) =
      -∑ j : ιL, u j • fderiv ℝ (P.lowerIneq j) (x₀, y₀) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [(hg j).hasFDerivAt.fun_neg.fderiv, smul_neg]
  rw [hψ_fderiv.fderiv, hL_eq, hsumU, hsumL] at hmul_stat
  have hcancel : lam • (fderiv ℝ P.lowerObj (x₀, y₀) - L) =
      -∑ j : ιL, (lam * w j) • fderiv ℝ (P.lowerIneq j) (x₀, y₀) := by
    rw [show fderiv ℝ P.lowerObj (x₀, y₀) - L =
        -∑ j : ιL, w j • fderiv ℝ (P.lowerIneq j) (x₀, y₀) by dsimp only [L]; abel,
      smul_neg, Finset.smul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
  rw [hcancel] at hmul_stat
  have hstat' : fderiv ℝ P.upperObj (x₀, y₀) +
      (∑ j : ιL, u j • fderiv ℝ (P.lowerIneq j) (x₀, y₀) -
        ∑ j : ιL, (lam * w j) • fderiv ℝ (P.lowerIneq j) (x₀, y₀)) +
      ∑ i : ιU, v i • fderiv ℝ (P.upperIneq i) (x₀, y₀) = 0 := by
    rw [← hmul_stat]; abel
  have hcomb : (∑ j : ιL, (u j - lam * w j) • fderiv ℝ (P.lowerIneq j) (x₀, y₀)) =
      (∑ j : ιL, u j • fderiv ℝ (P.lowerIneq j) (x₀, y₀)) -
        (∑ j : ιL, (lam * w j) • fderiv ℝ (P.lowerIneq j) (x₀, y₀)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ sub_smul _ _ _
  rwa [hcomb]

/-- **Ye–Zhu bilevel KKT necessity theorem**: at a bilevel feasible point `(x₀, y₀)` where `P` is
partially calm, lower-level functions are jointly convex (`IsFullyConvex`), objective and
constraint functions are differentiable at `(x₀, y₀)`, and both `HasLowerMFCQ` and `HasUpperMFCQ`
hold, there exist multipliers `(lam, v, u, w)` satisfying `P.IsBilevelKKT x₀ y₀ lam v u w`. -/
theorem exists_bilevelKKT_of_isPartiallyCalmAt
    (P : OptimisticProgram X Y ιU ιL) {x₀ : X} {y₀ : Y}
    (hfeas : (x₀, y₀) ∈ P.bilevelFeasibleSet) (hconv : P.IsFullyConvex)
    (hF : DifferentiableAt ℝ P.upperObj (x₀, y₀)) (hf : DifferentiableAt ℝ P.lowerObj (x₀, y₀))
    (hG : ∀ i, DifferentiableAt ℝ (P.upperIneq i) (x₀, y₀))
    (hg : ∀ j, DifferentiableAt ℝ (P.lowerIneq j) (x₀, y₀))
    (hlmfcq : P.HasLowerMFCQ x₀ y₀) (humfcq : P.HasUpperMFCQ x₀ y₀)
    (hcalm : P.IsPartiallyCalmAt x₀ y₀) :
    ∃ (lam : ℝ) (v : ιU → ℝ) (u w : ιL → ℝ), P.IsBilevelKKT x₀ y₀ lam v u w := by
  obtain ⟨_, _, _, _, _, hbdd, _⟩ :=
    P.exists_lowerKKT_and_valueFn_bound_of_isFullyConvex hfeas.2 hconv hf hg hlmfcq
  obtain ⟨lamBar, hlamBar, hpen⟩ := P.exists_threshold_isLocalMinOn_of_isPartiallyCalmAt
    hfeas.2 (Eventually.of_forall hbdd) hF.continuousAt hcalm
  obtain ⟨v, u, w, hkkt⟩ := P.exists_bilevelKKT_of_isLocalMinOn_partialPenaltyObj hfeas hlamBar
    (hpen lamBar le_rfl) hconv hF hf hG hg hlmfcq humfcq
  exact ⟨lamBar, v, u, w, hkkt⟩

/-- $C^1$ specialization of `exists_bilevelKKT_of_isPartiallyCalmAt`. -/
theorem exists_bilevelKKT_of_isPartiallyCalmAt_contDiffAt
    (P : OptimisticProgram X Y ιU ιL) {x₀ : X} {y₀ : Y}
    (hfeas : (x₀, y₀) ∈ P.bilevelFeasibleSet) (hconv : P.IsFullyConvex)
    (hF : ContDiffAt ℝ 1 P.upperObj (x₀, y₀)) (hf : ContDiffAt ℝ 1 P.lowerObj (x₀, y₀))
    (hG : ∀ i, ContDiffAt ℝ 1 (P.upperIneq i) (x₀, y₀))
    (hg : ∀ j, ContDiffAt ℝ 1 (P.lowerIneq j) (x₀, y₀))
    (hlmfcq : P.HasLowerMFCQ x₀ y₀) (humfcq : P.HasUpperMFCQ x₀ y₀)
    (hcalm : P.IsPartiallyCalmAt x₀ y₀) :
    ∃ (lam : ℝ) (v : ιU → ℝ) (u w : ιL → ℝ), P.IsBilevelKKT x₀ y₀ lam v u w :=
  P.exists_bilevelKKT_of_isPartiallyCalmAt hfeas hconv
    (hF.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)
    (fun i ↦ (hG i).differentiableAt one_ne_zero)
    (fun j ↦ (hg j).differentiableAt one_ne_zero) hlmfcq humfcq hcalm

end BilevelKKTTheorem

end OptimisticProgram

/-! ### 4. Uniform-RHS Hoffman Bound and MMZ20 Linear Lower-Level Partial Calmness -/

section UniformHoffman

private theorem exists_norm_sum_smul_ge_of_linearIndependent_uniform
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : Finset ι) (a : ι → E) (hJ : LinearIndependent ℝ (fun j : J ↦ a j.1)) :
    ∃ c > 0, ∀ μ : ι → ℝ, Real.sqrt (∑ j ∈ J, (μ j) ^ 2) ≤ c * ‖∑ j ∈ J, μ j • a j‖ := by
  classical
  by_cases hne : J.Nonempty
  · have : Nonempty J := hne.to_subtype
    let T : EuclideanSpace ℝ J →L[ℝ] E := LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ ∑ j : J, w j • a j.1
        map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
    have hT_inj : ∀ w : EuclideanSpace ℝ J, T w = 0 → w = 0 := fun w hw ↦ by
      ext j; exact (Fintype.linearIndependent_iff.mp hJ) (fun j ↦ w j)
        (by simpa [T, Fintype.linearCombination_apply] using hw) j
    obtain ⟨j₀, hj₀⟩ := hne
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ J) 1).exists_isMinOn
      ⟨EuclideanSpace.single ⟨j₀, hj₀⟩ (1 : ℝ), by simp [PiLp.norm_single]⟩
      (continuous_norm.comp T.continuous).continuousOn
    have hδ_pos : 0 < ‖T w₀‖ := norm_pos_iff.mpr fun h0 ↦ by
      have hw0 := hT_inj w₀ h0
      rw [Metric.mem_sphere, hw0, dist_zero_right, norm_zero] at hw₀_mem; norm_num at hw₀_mem
    refine ⟨‖T w₀‖⁻¹, inv_pos.mpr hδ_pos, fun μ ↦ ?_⟩
    let w : EuclideanSpace ℝ J := (WithLp.equiv 2 (J → ℝ)).symm fun j : J ↦ μ j.1
    have hw_norm : ‖w‖ = Real.sqrt (∑ j ∈ J, (μ j) ^ 2) := by
      rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort J fun j ↦ (μ j) ^ 2]
      exact congrArg Real.sqrt <| Finset.sum_congr rfl fun _ _ ↦ by simp [w, Real.norm_eq_abs]
    have hTw : T w = ∑ j ∈ J, μ j • a j := Finset.sum_coe_sort J fun j ↦ μ j • a j
    rw [← hw_norm, ← hTw]
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hunit : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : EuclideanSpace ℝ J) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hwn_pos.ne']
      have hle : ‖T w₀‖ ≤ ‖w‖⁻¹ * ‖T w‖ := by
        simpa [map_smul, norm_smul, norm_inv, norm_norm] using hw₀_min hunit
      have hmul : ‖T w₀‖ * ‖w‖ ≤ ‖T w‖ := by
        have h := mul_le_mul_of_nonneg_right hle hwn_pos.le
        rwa [mul_comm (‖w‖⁻¹), mul_assoc, inv_mul_cancel₀ hwn_pos.ne', mul_one] at h
      calc ‖w‖ = ‖T w₀‖⁻¹ * (‖T w₀‖ * ‖w‖) := (inv_mul_cancel_left₀ hδ_pos.ne' _).symm
        _ ≤ ‖T w₀‖⁻¹ * ‖T w‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ_pos.le)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; exact ⟨1, zero_lt_one, fun _ ↦ by simp [hne]⟩

/-- **Uniform-RHS Hoffman bound**: in a finite-dimensional real inner product space `E`, for any
finite family `a : ι → E`, there exists `C > 0` depending only on `a` (and not on `b : ι → ℝ`)
such that whenever `{y | ∀ i, ⟪a i, y⟫ ≤ b i}` is nonempty, any `x : E` lies within distance
`C * √(∑ i, (max 0 (⟪a i, x⟫ - b i)) ^ 2)` of a feasible point `y`. -/
theorem exists_uniform_hoffman_bound {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (a : ι → E) :
    ∃ C > 0, ∀ b : ι → ℝ, ({y : E | ∀ i, ⟪a i, y⟫_ℝ ≤ b i}).Nonempty →
      ∀ x : E, ∃ y, (∀ i, ⟪a i, y⟫_ℝ ≤ b i) ∧
        ‖x - y‖ ≤ C * Real.sqrt (∑ i, (max 0 (⟪a i, x⟫_ℝ - b i)) ^ 2) := by
  classical
  have hbound : ∀ J : Finset ι, ∃ cJ > 0, LinearIndependent ℝ (fun j : J ↦ a j.1) →
      ∀ μ : ι → ℝ, Real.sqrt (∑ j ∈ J, (μ j) ^ 2) ≤ cJ * ‖∑ j ∈ J, μ j • a j‖ := fun J ↦ by
    by_cases hJ : LinearIndependent ℝ (fun j : J ↦ a j.1)
    · obtain ⟨cJ, hcJ_pos, hcJ⟩ := exists_norm_sum_smul_ge_of_linearIndependent_uniform J a hJ
      exact ⟨cJ, hcJ_pos, fun _ ↦ hcJ⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hJ⟩
  choose cJ hcJ_pos hcJ using hbound
  let C : ℝ := 1 + ∑ J : Finset ι, cJ J
  have hC_pos : 0 < C :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun J _ ↦ (hcJ_pos J).le)
  have hcJ_le (J : Finset ι) : cJ J ≤ C := by
    have := Finset.single_le_sum (fun K _ ↦ (hcJ_pos K).le) (Finset.mem_univ J); linarith
  refine ⟨C, hC_pos, fun b hne x ↦ ?_⟩
  let S : Set E := {y : E | ∀ i, ⟪a i, y⟫_ℝ ≤ b i}
  have hS : TauCeti.IsConvexPolyhedron S := TauCeti.isConvexPolyhedron_halfspaceInter a b
  let p := GameTheory.hilbertProjection S hne hS.isClosed.isComplete hS.convex x
  have hp : p ∈ S := GameTheory.hilbertProjection_mem S hne hS.isClosed.isComplete hS.convex x
  refine ⟨p, hp, ?_⟩
  obtain ⟨c₀, hc₀_nonneg, hc₀_inact, hv_sum⟩ :=
    TauCeti.mem_active_cone_of_forall_inner_le_zero a b hp fun y hy ↦
      GameTheory.inner_hilbertProjection_le_zero hne hS.isClosed.isComplete hS.convex x hy
  obtain ⟨J, μ, hJli, hμ_nonneg, _, hμ_supp, hvμ⟩ :=
    TauCeti.exists_linearIndependent_nonneg_sum_eq hc₀_nonneg hv_sum
  have hμ_active (j : ι) : μ j * (⟪a j, p⟫_ℝ - b j) = 0 := by
    rcases (hp j).eq_or_lt with heq | hlt
    · simp [heq]
    · simp [hμ_supp j (hc₀_inact j hlt)]
  have hsq : ‖x - p‖ ^ 2 ≤
      C * ‖x - p‖ * Real.sqrt (∑ i : ι, (max 0 (⟪a i, x⟫_ℝ - b i)) ^ 2) := by
    have hinner : ‖x - p‖ ^ 2 = ∑ j ∈ J, μ j * (⟪a j, x⟫_ℝ - b j) := by
      rw [← real_inner_self_eq_norm_sq,
        show ⟪x - p, x - p⟫_ℝ = ⟪∑ j ∈ J, μ j • a j, x - p⟫_ℝ by rw [hvμ], sum_inner]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_smul_left, inner_sub_right]; linarith [hμ_active j]
    have hmu_bound : Real.sqrt (∑ j ∈ J, (μ j) ^ 2) ≤ C * ‖x - p‖ :=
      (hcJ J hJli μ).trans <| by
        rw [← hvμ]; exact mul_le_mul_of_nonneg_right (hcJ_le J) (norm_nonneg _)
    calc ‖x - p‖ ^ 2 = ∑ j ∈ J, μ j * (⟪a j, x⟫_ℝ - b j) := hinner
      _ ≤ ∑ j ∈ J, μ j * max 0 (⟪a j, x⟫_ℝ - b j) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_max_right 0 _) (hμ_nonneg j)
      _ ≤ Real.sqrt (∑ j ∈ J, (μ j) ^ 2) *
            Real.sqrt (∑ j ∈ J, (max 0 (⟪a j, x⟫_ℝ - b j)) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt J μ (fun j ↦ max 0 (⟪a j, x⟫_ℝ - b j))
      _ ≤ (C * ‖x - p‖) * Real.sqrt (∑ i : ι, (max 0 (⟪a i, x⟫_ℝ - b i)) ^ 2) :=
          mul_le_mul hmu_bound (Real.sqrt_le_sqrt (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
            sq_nonneg _)) (Real.sqrt_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg _))
  by_cases h0 : ‖x - p‖ = 0
  · rw [h0]; exact mul_nonneg hC_pos.le (Real.sqrt_nonneg _)
  · exact le_of_mul_le_mul_left (by nlinarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

end UniformHoffman

namespace OptimisticProgram

section MMZLinearLowerLevel

/-- Boundedness below and uniform Hoffman error bound for linear lower-level problems. -/
theorem linear_lowerLevel_bddBelow_and_errorBound
    {X Y ιU ιL : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Finite ιL] (P : OptimisticProgram X Y ιU ιL)
    {x₀ : X} {y₀ : Y} (c : Y) (A : ιL → X → ℝ) (b : ιL → Y) (d : ιL → ℝ)
    (hf : ∀ p : X × Y, P.lowerObj p = ⟪c, p.2⟫_ℝ)
    (hg : ∀ j (p : X × Y), P.lowerIneq j p = A j p.1 + ⟪b j, p.2⟫_ℝ - d j)
    (hy₀ : y₀ ∈ P.lowerOptSet x₀) :
    (∀ x : X, BddBelow (P.lowerObj ∘ Prod.mk x '' P.lowerFeasibleSet x)) ∧
      ∃ C > 0, ∀ x : X, ∀ y ∈ P.lowerFeasibleSet x,
        ∃ yStar ∈ P.lowerOptSet x, ‖y - yStar‖ ≤ C * (P.lowerObj (x, y) - P.lowerValueFn x) := by
  classical
  cases nonempty_fintype ιL
  obtain ⟨w, hw_nn, _, hwc⟩ := TauCeti.mem_active_cone_of_forall_inner_le_zero b
    (fun j ↦ d j - A j x₀) (fun j ↦ by have := hy₀.1 j; rw [hg j (x₀, y₀)] at this; linarith)
    (fun y hy ↦ by
      have hle := hy₀.2 y (fun j ↦ by rw [hg j (x₀, y)]; linarith [hy j])
      rw [hf (x₀, y₀), hf (x₀, y)] at hle; rw [inner_neg_left, inner_sub_right]; linarith)
  have hbdd : ∀ x : X, BddBelow (P.lowerObj ∘ Prod.mk x '' P.lowerFeasibleSet x) := fun x ↦ by
    refine ⟨∑ j, w j * (A j x - d j), Set.forall_mem_image.2 fun y hy ↦ ?_⟩
    dsimp only [Function.comp_def]
    have hsum_le : ∑ j, w j * ⟪b j, y⟫_ℝ ≤ ∑ j, w j * (d j - A j x) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (by have := hy j; rw [hg j (x, y)] at this; linarith) (hw_nn j)
    have hinner : P.lowerObj (x, y) = -∑ j, w j * ⟪b j, y⟫_ℝ := by
      rw [hf (x, y), show c = -∑ j, w j • b j by rw [← hwc, neg_neg], inner_neg_left, sum_inner]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ real_inner_smul_left _ _ _
    have hneg : -∑ j, w j * (d j - A j x) = ∑ j, w j * (A j x - d j) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  obtain ⟨C, hC_pos, hhoff⟩ := exists_uniform_hoffman_bound (Sum.elim b (fun _ : Unit ↦ c))
  refine ⟨hbdd, C, hC_pos, fun x y hy ↦ ?_⟩
  let v := P.lowerValueFn x
  have hv_le_y : v ≤ P.lowerObj (x, y) := P.lowerValueFn_le_of_mem (hbdd x) hy
  have hseq : ∀ k : ℕ, ∃ yk : Y, yk ∈ P.lowerFeasibleSet x ∧
      P.lowerObj (x, yk) ≤ v + 1 / ((k : ℝ) + 1) ∧
      ‖y - yk‖ ≤ C * (P.lowerObj (x, y) - v) := fun k ↦ by
    let eps : ℝ := 1 / ((k : ℝ) + 1)
    have heps_pos : 0 < eps := by positivity
    let rhs : ιL ⊕ Unit → ℝ := Sum.elim (fun j ↦ d j - A j x) (fun _ ↦ v + eps)
    have hne_rhs :
        ({y' : Y | ∀ idx, ⟪Sum.elim b (fun _ : Unit ↦ c) idx, y'⟫_ℝ ≤ rhs idx}).Nonempty := by
      have hne_img : (P.lowerObj ∘ Prod.mk x '' P.lowerFeasibleSet x).Nonempty :=
        ⟨P.lowerObj (x, y), y, hy, rfl⟩
      obtain ⟨r, ⟨y_eps, hy_eps, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hne_img
        (show sInf (P.lowerObj ∘ Prod.mk x '' P.lowerFeasibleSet x) < v + eps by
          rw [← lowerValueFn_def]; linarith)
      refine ⟨y_eps, fun idx ↦ ?_⟩
      cases idx with
      | inl j =>
        have := hy_eps j; rw [hg j (x, y_eps)] at this; simp only [Sum.elim_inl, rhs]; linarith
      | inr _ => simp only [Sum.elim_inr, rhs, ← hf (x, y_eps)]; exact hr_lt.le
    obtain ⟨yk, hyk_in, hyk_dist⟩ := hhoff rhs hne_rhs y
    have hyk_feas : yk ∈ P.lowerFeasibleSet x := fun j ↦ by
      have hj := hyk_in (Sum.inl j); simp only [Sum.elim_inl, rhs] at hj
      rw [hg j (x, yk)]; linarith
    have hyk_obj : P.lowerObj (x, yk) ≤ v + eps := by
      have hunit := hyk_in (Sum.inr ()); simp only [Sum.elim_inr, rhs, ← hf (x, yk)] at hunit
      exact hunit
    have hviol : Real.sqrt
        (∑ idx : ιL ⊕ Unit, (max 0 (⟪Sum.elim b (fun _ : Unit ↦ c) idx, y⟫_ℝ - rhs idx)) ^ 2) ≤
        P.lowerObj (x, y) - v := by
      rw [Fintype.sum_sum_type]
      have hzeroL : ∑ j : ιL, (max 0 (⟪b j, y⟫_ℝ - (d j - A j x))) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have := hy j; rw [hg j (x, y)] at this
          rw [max_eq_left (by linarith : ⟪b j, y⟫_ℝ - (d j - A j x) ≤ 0), sq, mul_zero]
      have hunit_sum : (∑ _ : Unit, (max 0 (⟪c, y⟫_ℝ - (v + eps))) ^ 2) =
          (max 0 (⟪c, y⟫_ℝ - (v + eps))) ^ 2 := by simp
      simp only [Sum.elim_inl, Sum.elim_inr, rhs]
      rw [hzeroL, hunit_sum, zero_add, Real.sqrt_sq (le_max_left _ _), ← hf (x, y)]
      exact max_le (sub_nonneg.2 hv_le_y) (by linarith)
    exact ⟨yk, hyk_feas, hyk_obj, hyk_dist.trans (mul_le_mul_of_nonneg_left hviol hC_pos.le)⟩
  choose yk hyk_feas hyk_obj hyk_dist using hseq
  obtain ⟨yStar, hyStar_B, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall y (C * (P.lowerObj (x, y) - v))).tendsto_subseq fun k ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hyk_dist k
  have hyStar_feas : yStar ∈ P.lowerFeasibleSet x := fun j ↦ by
    have hcont : Continuous (fun z : Y ↦ P.lowerIneq j (x, z)) := by
      rw [show (fun z : Y ↦ P.lowerIneq j (x, z)) = fun z ↦ A j x + ⟪b j, z⟫_ℝ - d j from
        funext fun z ↦ hg j (x, z)]
      exact (continuous_const.add (continuous_const.inner continuous_id)).sub continuous_const
    exact le_of_tendsto (hcont.continuousAt.tendsto.comp hφ_lim)
      (Eventually.of_forall fun k ↦ hyk_feas (φ k) j)
  have hyStar_obj : P.lowerObj (x, yStar) ≤ v := by
    have hcont : Continuous (fun z : Y ↦ P.lowerObj (x, z)) := by
      rw [show (fun z : Y ↦ P.lowerObj (x, z)) = fun z ↦ ⟪c, z⟫_ℝ from funext fun z ↦ hf (x, z)]
      exact continuous_const.inner continuous_id
    have hlim_rhs : Tendsto (fun k : ℕ ↦ v + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 v) := by
      simpa [one_div] using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
    exact le_of_tendsto_of_tendsto (hcont.continuousAt.tendsto.comp hφ_lim) hlim_rhs
      (Eventually.of_forall fun k ↦ hyk_obj (φ k))
  refine ⟨yStar, (P.mem_lowerOptSet_iff_of_bddBelow (hbdd x)).2 ⟨hyStar_feas, hyStar_obj⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hyStar_B; exact hyStar_B

/-- **MMZ20 theorem (locally Lipschitz version)**: if `P.upperIneq i (x, y) = G₀ i x` depends
only on `x`, `P.lowerObj (x, y) = ⟪c, y⟫`, `P.lowerIneq j (x, y) = A j x + ⟪b j, y⟫ - d j`
(with completely arbitrary `A : ιL → X → ℝ`), and `P.upperObj` is locally Lipschitz near
`(x₀, y₀)`, then `P` is partially calm at every local minimizer `(x₀, y₀) ∈ P.bilevelFeasibleSet`
on `P.bilevelFeasibleSet`. -/
theorem isPartiallyCalmAt_of_linear_lowerLevel_of_lipschitz
    {X Y ιU ιL : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Finite ιL] (P : OptimisticProgram X Y ιU ιL)
    {x₀ : X} {y₀ : Y} (G₀ : ιU → X → ℝ) (c : Y) (A : ιL → X → ℝ) (b : ιL → Y) (d : ιL → ℝ)
    (hG : ∀ i (p : X × Y), P.upperIneq i p = G₀ i p.1)
    (hf : ∀ p : X × Y, P.lowerObj p = ⟪c, p.2⟫_ℝ)
    (hg : ∀ j (p : X × Y), P.lowerIneq j p = A j p.1 + ⟪b j, p.2⟫_ℝ - d j)
    (hfeas : (x₀, y₀) ∈ P.bilevelFeasibleSet)
    (hmin : IsLocalMinOn P.upperObj P.bilevelFeasibleSet (x₀, y₀))
    (hlip : ∃ L > 0, ∃ W ∈ 𝓝 (x₀, y₀),
      ∀ p ∈ W, ∀ q ∈ W, |P.upperObj p - P.upperObj q| ≤ L * ‖p - q‖) :
    P.IsPartiallyCalmAt x₀ y₀ := by
  obtain ⟨hbdd, C, hC_pos, herr⟩ :=
    P.linear_lowerLevel_bddBelow_and_errorBound c A b d hf hg hfeas.2
  obtain ⟨L, hL_pos, W, hW, hlipW⟩ := hlip
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhds_iff.1 hW
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhds_iff.1 hmin
  let r₀ : ℝ := min r₁ r₂
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos hr₂_pos
  rw [isPartiallyCalmAt_iff_norm]
  refine ⟨L * C, mul_pos hL_pos hC_pos, r₀ / 2, half_pos hr₀_pos,
    r₀ / (2 * C), by positivity, fun x y hx hy hxy_feas hδ ↦ ?_⟩
  obtain ⟨yStar, hyStar_opt, hyStar_dist⟩ := herr x y hxy_feas.2
  have hdiff_nn : 0 ≤ P.lowerObj (x, y) - P.lowerValueFn x :=
    sub_nonneg.2 (P.lowerValueFn_le_of_mem (hbdd x) hxy_feas.2)
  rw [abs_of_nonneg hdiff_nn] at hδ ⊢
  have hyStar_bilevel : (x, yStar) ∈ P.bilevelFeasibleSet := ⟨fun i ↦ by
    have := hxy_feas.1 i; rwa [hG i (x, y), ← hG i (x, yStar)] at this, hyStar_opt⟩
  have hxy_ball_r₀ : (x, y) ∈ Metric.ball (x₀, y₀) r₀ := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff]
    exact ⟨by linarith, by linarith⟩
  have hyStar_ball_r₀ : (x, yStar) ∈ Metric.ball (x₀, y₀) r₀ := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff]
    have hyStar_lt : ‖yStar - y‖ < r₀ / 2 := by
      rw [norm_sub_rev]
      calc ‖y - yStar‖ ≤ C * (P.lowerObj (x, y) - P.lowerValueFn x) := hyStar_dist
        _ < C * (r₀ / (2 * C)) := mul_lt_mul_of_pos_left hδ hC_pos
        _ = r₀ / 2 := by field_simp [hC_pos.ne']
    exact ⟨by linarith, by linarith [norm_sub_le_norm_sub_add_norm_sub yStar y y₀]⟩
  have hmin_yStar : P.upperObj (x₀, y₀) ≤ P.upperObj (x, yStar) :=
    hr₂ (Metric.ball_subset_ball (min_le_right r₁ r₂) hyStar_ball_r₀) hyStar_bilevel
  have hlip_pair : P.upperObj (x, yStar) - P.upperObj (x, y) ≤ L * ‖(x, yStar) - (x, y)‖ :=
    (le_abs_self _).trans (hlipW (x, yStar) (hr₁ (Metric.ball_subset_ball (min_le_left _ _)
      hyStar_ball_r₀)) (x, y) (hr₁ (Metric.ball_subset_ball (min_le_left _ _) hxy_ball_r₀)))
  rw [show ‖(x, yStar) - (x, y)‖ = ‖y - yStar‖ by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
      max_eq_right (norm_nonneg _), norm_sub_rev]] at hlip_pair
  nlinarith [mul_le_mul_of_nonneg_left hyStar_dist hL_pos.le]

/-- **Mehlitz–Minchenko–Zemkoho (2020) theorem ($C^1$ version)**: if `P.upperIneq i (x, y) = G₀ i x`
depends only on `x`, `P.lowerObj (x, y) = ⟪c, y⟫`, `P.lowerIneq j (x, y) = A j x + ⟪b j, y⟫ - d j`
(with arbitrary `A : ιL → X → ℝ`), and `P.upperObj` is $C^1$ at `(x₀, y₀)`, then `P` is partially
calm at every local minimizer `(x₀, y₀) ∈ P.bilevelFeasibleSet` on `P.llvfFeasibleSet`. -/
theorem isPartiallyCalmAt_of_linear_lowerLevel
    {X Y ιU ιL : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Finite ιL] (P : OptimisticProgram X Y ιU ιL)
    {x₀ : X} {y₀ : Y} (G₀ : ιU → X → ℝ) (c : Y) (A : ιL → X → ℝ) (b : ιL → Y) (d : ιL → ℝ)
    (hG : ∀ i (p : X × Y), P.upperIneq i p = G₀ i p.1)
    (hf : ∀ p : X × Y, P.lowerObj p = ⟪c, p.2⟫_ℝ)
    (hg : ∀ j (p : X × Y), P.lowerIneq j p = A j p.1 + ⟪b j, p.2⟫_ℝ - d j)
    (hfeas : (x₀, y₀) ∈ P.bilevelFeasibleSet)
    (hmin : IsLocalMinOn P.upperObj P.llvfFeasibleSet (x₀, y₀))
    (hF : ContDiffAt ℝ 1 P.upperObj (x₀, y₀)) :
    P.IsPartiallyCalmAt x₀ y₀ := by
  obtain ⟨K, W, hW, hlipW⟩ := hF.exists_lipschitzOnWith
  refine P.isPartiallyCalmAt_of_linear_lowerLevel_of_lipschitz G₀ c A b d hG hf hg hfeas
    (hmin.mono P.bilevelFeasibleSet_subset_llvfFeasibleSet)
    ⟨max (K : ℝ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), W, hW, fun p hp q hq ↦ ?_⟩
  have hd := hlipW.dist_le_mul p hp q hq; rw [Real.dist_eq, dist_eq_norm] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- **Combined MMZ20 + Ye–Zhu bilevel KKT necessity theorem**: for a linear lower-level problem
with convex differentiable `A j` and differentiable `G₀ i`, any local minimizer `(x₀, y₀)` on
`P.llvfFeasibleSet` satisfying `HasLowerMFCQ` and `HasUpperMFCQ` admits bilevel KKT multipliers. -/
theorem exists_bilevelKKT_of_isLocalMinOn_linear_lowerLevel
    {X Y ιU ιL : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype ιU] [Fintype ιL] (P : OptimisticProgram X Y ιU ιL)
    {x₀ : X} {y₀ : Y} (G₀ : ιU → X → ℝ) (c : Y) (A : ιL → X → ℝ) (b : ιL → Y) (d : ιL → ℝ)
    (hG : ∀ i (p : X × Y), P.upperIneq i p = G₀ i p.1)
    (hf : ∀ p : X × Y, P.lowerObj p = ⟪c, p.2⟫_ℝ)
    (hg : ∀ j (p : X × Y), P.lowerIneq j p = A j p.1 + ⟪b j, p.2⟫_ℝ - d j)
    (hA_conv : ∀ j, ConvexOn ℝ Set.univ (A j)) (hG_diff : ∀ i, DifferentiableAt ℝ (G₀ i) x₀)
    (hA_diff : ∀ j, DifferentiableAt ℝ (A j) x₀) (hfeas : (x₀, y₀) ∈ P.bilevelFeasibleSet)
    (hmin : IsLocalMinOn P.upperObj P.llvfFeasibleSet (x₀, y₀))
    (hF : ContDiffAt ℝ 1 P.upperObj (x₀, y₀))
    (hlmfcq : P.HasLowerMFCQ x₀ y₀) (humfcq : P.HasUpperMFCQ x₀ y₀) :
    ∃ (lam : ℝ) (v : ιU → ℝ) (u w : ιL → ℝ), P.IsBilevelKKT x₀ y₀ lam v u w := by
  have hcalm := P.isPartiallyCalmAt_of_linear_lowerLevel G₀ c A b d hG hf hg hfeas hmin hF
  have hf_conv : ConvexOn ℝ Set.univ P.lowerObj := by
    rw [show P.lowerObj = fun p : X × Y ↦ ⟪c, p.2⟫_ℝ from funext hf]
    exact ⟨convex_univ, fun p₁ _ p₂ _ s t _ _ _ ↦ by
      change ⟪c, s • p₁.2 + t • p₂.2⟫_ℝ ≤ s * ⟪c, p₁.2⟫_ℝ + t * ⟪c, p₂.2⟫_ℝ
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]⟩
  have hg_conv : ∀ j, ConvexOn ℝ Set.univ (P.lowerIneq j) := fun j ↦ by
    rw [show P.lowerIneq j = fun p : X × Y ↦ A j p.1 + ⟪b j, p.2⟫_ℝ - d j from funext (hg j)]
    refine ⟨convex_univ, fun p₁ _ p₂ _ s t hs ht hst ↦ ?_⟩
    have hA := (hA_conv j).2 (mem_univ p₁.1) (mem_univ p₂.1) hs ht hst
    change A j (s • p₁.1 + t • p₂.1) + ⟪b j, s • p₁.2 + t • p₂.2⟫_ℝ - d j ≤
      s * (A j p₁.1 + ⟪b j, p₁.2⟫_ℝ - d j) + t * (A j p₂.1 + ⟪b j, p₂.2⟫_ℝ - d j)
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [smul_eq_mul] at hA
    have hd_eq : (s + t) * d j = d j := by rw [hst, one_mul]
    linarith
  have hf_diff : DifferentiableAt ℝ P.lowerObj (x₀, y₀) := by
    rw [show P.lowerObj = fun p : X × Y ↦ ⟪c, p.2⟫_ℝ from funext hf]
    exact (innerSL ℝ c).differentiableAt.comp (x₀, y₀) hasFDerivAt_snd.differentiableAt
  have hG_diff' : ∀ i, DifferentiableAt ℝ (P.upperIneq i) (x₀, y₀) := fun i ↦ by
    rw [show P.upperIneq i = fun p : X × Y ↦ G₀ i p.1 from funext (hG i)]
    exact (hG_diff i).comp (x₀, y₀) hasFDerivAt_fst.differentiableAt
  have hg_diff' : ∀ j, DifferentiableAt ℝ (P.lowerIneq j) (x₀, y₀) := fun j ↦ by
    rw [show P.lowerIneq j = fun p : X × Y ↦ A j p.1 + ⟪b j, p.2⟫_ℝ - d j from funext (hg j)]
    exact (((hA_diff j).comp (x₀, y₀) hasFDerivAt_fst.differentiableAt).add
      ((innerSL ℝ (b j)).differentiableAt.comp (x₀, y₀)
        hasFDerivAt_snd.differentiableAt)).sub_const _
  exact P.exists_bilevelKKT_of_isPartiallyCalmAt hfeas ⟨hf_conv, hg_conv⟩
    (hF.differentiableAt one_ne_zero) hf_diff hG_diff' hg_diff' hlmfcq humfcq hcalm

end MMZLinearLowerLevel

end OptimisticProgram

/-! ### 5. Concrete Witnesses on `ℝ` -/

section Witnesses

/-- Positive witness on `ℝ`: the linear lower-level optimistic bilevel program
`min {2x - y | -x ≤ 0, y ∈ argmin {y' | 1 - x - y' ≤ 0, y' - 2 ≤ 0}}` attains its global
minimum at `(0, 1)`, satisfies partial calmness (via MMZ20), `HasLowerMFCQ`, `HasUpperMFCQ`, and
admits explicit bilevel KKT multipliers `lam = 2, v = ![3], u = ![1, 0], w = ![1, 0]` (with
strictly negative effective lower multiplier `u 0 - lam * w 0 = -1`). -/
theorem exists_linear_lowerLevel_bilevelKKT_witness :
    ∃ (P : OptimisticProgram ℝ ℝ (Fin 1) (Fin 2)),
      (0, 1) ∈ P.bilevelFeasibleSet ∧ IsMinOn P.upperObj P.llvfFeasibleSet (0, 1) ∧
      P.IsPartiallyCalmAt 0 1 ∧ P.HasLowerMFCQ 0 1 ∧ P.HasUpperMFCQ 0 1 ∧
      P.IsBilevelKKT 0 1 2 ![3] ![1, 0] ![1, 0] := by
  let P : OptimisticProgram ℝ ℝ (Fin 1) (Fin 2) :=
    ⟨fun p ↦ 2 * p.1 - p.2, fun p ↦ p.2, fun _ p ↦ -p.1,
      fun j p ↦ if j = 0 then 1 - p.1 - p.2 else p.2 - 2⟩
  have hlowerOpt : ∀ x : ℝ, -1 ≤ x → 1 - x ∈ P.lowerOptSet x ∧ P.lowerValueFn x = 1 - x :=
    fun x hx ↦ by
      have hopt : 1 - x ∈ P.lowerOptSet x := ⟨fun j ↦ by fin_cases j <;> simp [P]; linarith,
        fun y' hy' ↦ by have h0 := hy' 0; dsimp only [P] at h0; norm_num at h0; linarith⟩
      exact ⟨hopt, P.lowerValueFn_eq_of_mem_lowerOptSet hopt⟩
  have hfeas₀ : (0, 1) ∈ P.bilevelFeasibleSet :=
    ⟨fun _ ↦ by simp [P], by simpa using (hlowerOpt 0 (by norm_num)).1⟩
  have hmin : IsMinOn P.upperObj P.llvfFeasibleSet (0, 1) := by
    rintro ⟨x, y⟩ ⟨hU, hL, hvf⟩
    have hx : 0 ≤ x := by have := hU 0; dsimp only [P] at this; linarith
    have hvx : P.lowerValueFn x = 1 - x := (hlowerOpt x (by linarith)).2
    have hy0 : 1 - x ≤ y := by have := hL 0; dsimp only [P] at this; norm_num at this; linarith
    have hy_le : y ≤ 1 - x := by simpa [P, hvx] using hvf
    change (2 : ℝ) * 0 - 1 ≤ 2 * x - y; linarith
  have hcalm : P.IsPartiallyCalmAt 0 1 := by
    refine P.isPartiallyCalmAt_of_linear_lowerLevel (fun _ x ↦ -x) (1 : ℝ)
      (fun j x ↦ if j = 0 then 1 - x else 0) (fun j ↦ if j = 0 then -1 else 1)
      (fun j ↦ if j = 0 then 0 else 2) (fun _ _ ↦ rfl) (fun p ↦ by simp [P])
      (fun j p ↦ by fin_cases j <;> simp [P]; ring) hfeas₀ hmin.isLocalMinOn
      ((contDiffAt_const.mul contDiffAt_fst).sub contDiffAt_snd)
  have hd_f_y : HasFDerivAt (fun y : ℝ ↦ P.lowerObj (0, y)) (ContinuousLinearMap.id ℝ ℝ) 1 :=
    hasFDerivAt_id 1
  have hd_g0_y : HasFDerivAt (fun y : ℝ ↦ P.lowerIneq 0 (0, y))
      (-ContinuousLinearMap.id ℝ ℝ) 1 :=
    (((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) 1).fun_sub (hasFDerivAt_id 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [P])).congr_fderiv (by simp)
  have hd_g0 : HasFDerivAt (fun p : ℝ × ℝ ↦ P.lowerIneq 0 p)
      (-ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) :=
    ((((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (0, 1)).fun_sub hasFDerivAt_fst).fun_sub
      hasFDerivAt_snd).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ by simp [P])).congr_fderiv (by simp)
  have hd_G0 : HasFDerivAt (fun p : ℝ × ℝ ↦ P.upperIneq 0 p)
      (-ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 1) := hasFDerivAt_fst.fun_neg
  have hd_F : HasFDerivAt P.upperObj
      ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) :=
    (hasFDerivAt_fst.const_mul 2).fun_sub hasFDerivAt_snd
  have hlmfcq : P.HasLowerMFCQ 0 1 := ⟨1, fun j hj ↦ by
    fin_cases j
    · change fderiv ℝ (fun y ↦ P.lowerIneq 0 (0, y)) 1 1 < 0; rw [hd_g0_y.fderiv]; norm_num
    · simp [P] at hj; norm_num at hj⟩
  have humfcq : P.HasUpperMFCQ 0 1 := ⟨(1, 1), fun j hj ↦ by
    fin_cases j
    · change fderiv ℝ (P.lowerIneq 0) (0, 1) (1, 1) < 0; rw [hd_g0.fderiv]; norm_num
    · simp [P] at hj; norm_num at hj,
    fun i _ ↦ by
      fin_cases i; change fderiv ℝ (P.upperIneq 0) (0, 1) (1, 1) < 0; rw [hd_G0.fderiv]; norm_num⟩
  have hkkt : P.IsBilevelKKT 0 1 2 ![3] ![1, 0] ![1, 0] := by
    refine ⟨hfeas₀, by norm_num, fun i ↦ by fin_cases i; norm_num,
      fun i ↦ by fin_cases i; simp [P], fun j ↦ by fin_cases j <;> norm_num,
      fun j ↦ by fin_cases j <;> simp [P], fun j ↦ by fin_cases j <;> norm_num,
      fun j ↦ by fin_cases j <;> simp [P], ?_, ?_⟩
    · refine ContinuousLinearMap.ext fun dy ↦ ?_
      change (fderiv ℝ (fun y ↦ P.lowerObj (0, y)) 1 +
          ∑ j : Fin 2, (![1, 0] : Fin 2 → ℝ) j • fderiv ℝ (fun y ↦ P.lowerIneq j (0, y)) 1) dy = 0
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        add_apply, smul_apply, smul_eq_mul, zero_mul, add_zero, hd_f_y.fderiv, hd_g0_y.fderiv,
        neg_apply, ContinuousLinearMap.id_apply]; ring
    · refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_
      simp only [Fin.sum_univ_two, Fin.isValue, Fin.sum_univ_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, add_apply, smul_apply, smul_eq_mul, hd_F.fderiv, hd_g0.fderiv,
        hd_G0.fderiv, sub_apply, neg_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', zero_apply]; ring
  exact ⟨P, hfeas₀, hmin, hcalm, hlmfcq, humfcq, hkkt⟩

/-- Negative / sharpness witness on `ℝ` (Ye–Zhu 1995): the program
`F(x, y) = -x - y`, `G(x, y) = -x`, `f(x, y) = x^2 * y`, `g(x, y) = (-y, y - 1)` has `(0, 1)` as a
local minimizer on both `bilevelFeasibleSet` and `llvfFeasibleSet` where both `HasLowerMFCQ` and
`HasUpperMFCQ` hold, yet partial calmness fails (`¬ P.IsPartiallyCalmAt 0 1`) and no bilevel KKT
multipliers exist at `(0, 1)`. -/
theorem exists_not_isPartiallyCalmAt_localMin_witness :
    ∃ (P : OptimisticProgram ℝ ℝ (Fin 1) (Fin 2)),
      (0, 1) ∈ P.bilevelFeasibleSet ∧ IsLocalMinOn P.upperObj P.bilevelFeasibleSet (0, 1) ∧
      IsLocalMinOn P.upperObj P.llvfFeasibleSet (0, 1) ∧ P.HasLowerMFCQ 0 1 ∧
      P.HasUpperMFCQ 0 1 ∧ ¬ P.IsPartiallyCalmAt 0 1 ∧
      ¬ ∃ (lam : ℝ) (v : Fin 1 → ℝ) (u w : Fin 2 → ℝ), P.IsBilevelKKT 0 1 lam v u w := by
  let P : OptimisticProgram ℝ ℝ (Fin 1) (Fin 2) :=
    ⟨fun p ↦ -p.1 - p.2, fun p ↦ p.1 ^ 2 * p.2, fun _ p ↦ -p.1,
      fun j p ↦ if j = 0 then -p.2 else p.2 - 1⟩
  have hval_zero : ∀ x : ℝ, P.lowerValueFn x = 0 := fun x ↦ by
    have h0_opt : (0 : ℝ) ∈ P.lowerOptSet x := ⟨fun j ↦ by fin_cases j <;> simp [P],
      fun y' hy' ↦ by
        have hy0 : 0 ≤ y' := by have := hy' 0; dsimp only [P] at this; norm_num at this; linarith
        change x ^ 2 * 0 ≤ x ^ 2 * y'; rw [mul_zero]; exact mul_nonneg (sq_nonneg x) hy0⟩
    simpa [P] using P.lowerValueFn_eq_of_mem_lowerOptSet h0_opt
  have hfeas₀ : (0, 1) ∈ P.bilevelFeasibleSet :=
    ⟨fun _ ↦ by simp [P], fun j ↦ by fin_cases j <;> simp [P], fun y' _ ↦ by simp [P]⟩
  have hmin_bi : IsLocalMinOn P.upperObj P.bilevelFeasibleSet (0, 1) := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    refine Filter.Eventually.mono (Metric.ball_mem_nhds (0, 1) one_pos) fun ⟨x, y⟩ hxy hbi ↦ ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hxy
    have hx_nn : 0 ≤ x := by have := hbi.1 0; dsimp only [P] at this; linarith
    have hy_le : y ≤ 1 := by have := hbi.2.1 1; dsimp only [P] at this; norm_num at this; linarith
    change -(0 : ℝ) - 1 ≤ -x - y
    rcases eq_or_lt_of_le hx_nn with rfl | hx_pos
    · linarith
    · have hy_eq : y = 0 := by
        have hle0 := hbi.2.2 0 (fun j ↦ by fin_cases j <;> simp [P])
        have hy_nn : 0 ≤ y := by
          have := hbi.2.1 0; dsimp only [P] at this; norm_num at this; linarith
        change x ^ 2 * y ≤ x ^ 2 * 0 at hle0; rw [mul_zero] at hle0
        exact (mul_eq_zero.1 (le_antisymm hle0 (mul_nonneg (sq_nonneg x) hy_nn))).resolve_left
          (pow_ne_zero 2 hx_pos.ne')
      linarith [abs_lt.1 hxy.1]
  have hmin_llvf : IsLocalMinOn P.upperObj P.llvfFeasibleSet (0, 1) :=
    (P.isLocalMinOn_bilevelFeasibleSet_iff_llvfFeasibleSet (Eventually.of_forall fun x ↦
      ⟨0, Set.forall_mem_image.2 fun y hy ↦ mul_nonneg (sq_nonneg x)
        (by have := hy 0; dsimp only [P] at this; norm_num at this; linarith)⟩)).1 hmin_bi
  have hd_g1_y : HasFDerivAt (fun y : ℝ ↦ P.lowerIneq 1 (0, y))
      (ContinuousLinearMap.id ℝ ℝ) 1 :=
    (((hasFDerivAt_id (1 : ℝ)).fun_sub (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [P])).congr_fderiv (by simp)
  have hd_g1 : HasFDerivAt (fun p : ℝ × ℝ ↦ P.lowerIneq 1 p)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) :=
    ((hasFDerivAt_snd.fun_sub (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (0, 1))).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ by simp [P])).congr_fderiv (by simp)
  have hd_G0 : HasFDerivAt (fun p : ℝ × ℝ ↦ P.upperIneq 0 p)
      (-ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 1) := hasFDerivAt_fst.fun_neg
  have hlmfcq : P.HasLowerMFCQ 0 1 := ⟨-1, fun j hj ↦ by
    fin_cases j
    · simp [P] at hj
    · change fderiv ℝ (fun y ↦ P.lowerIneq 1 (0, y)) 1 (-1) < 0; rw [hd_g1_y.fderiv]; norm_num⟩
  have humfcq : P.HasUpperMFCQ 0 1 := ⟨(1, -1), fun j hj ↦ by
    fin_cases j
    · simp [P] at hj
    · change fderiv ℝ (P.lowerIneq 1) (0, 1) (1, -1) < 0; rw [hd_g1.fderiv]; norm_num,
    fun i _ ↦ by
      fin_cases i; change fderiv ℝ (P.upperIneq 0) (0, 1) (1, -1) < 0; rw [hd_G0.fderiv]; norm_num⟩
  have hnot_calm : ¬ P.IsPartiallyCalmAt 0 1 := by
    intro hcalm
    obtain ⟨lam, hlam, r, hr, δ, hδ, h⟩ := (P.isPartiallyCalmAt_iff_norm 0 1).1 hcalm
    let t : ℝ := min (r / 2) (min (Real.sqrt δ / 2) (1 / (2 * lam)))
    have ht_pos : 0 < t := lt_min (half_pos hr) (lt_min (half_pos (Real.sqrt_pos.2 hδ))
      (by positivity))
    have ht_lt_r : ‖t - 0‖ < r := by
      rw [sub_zero, Real.norm_eq_abs, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    have hfeas_t : (t, 1) ∈ P.jointFeasibleSet :=
      ⟨fun _ ↦ by simp [P, ht_pos.le], fun j ↦ by fin_cases j <;> simp [P]⟩
    have hval_t : |P.lowerObj (t, 1) - P.lowerValueFn t| < δ := by
      rw [hval_zero t]; change |t ^ 2 * 1 - 0| < δ
      rw [mul_one, sub_zero, abs_of_nonneg (sq_nonneg t)]
      have ht_sq : t ^ 2 ≤ (Real.sqrt δ / 2) ^ 2 :=
        sq_le_sq' (by linarith [Real.sqrt_nonneg δ]) ((min_le_right _ _).trans (min_le_left _ _))
      rw [div_pow, Real.sq_sqrt hδ.le] at ht_sq; linarith
    have hpc := h t 1 ht_lt_r (by simpa using hr) hfeas_t hval_t
    rw [hval_zero t] at hpc
    change 0 ≤ -t - 1 - (-0 - 1) + lam * |t ^ 2 * 1 - 0| at hpc
    rw [mul_one, sub_zero, abs_of_nonneg (sq_nonneg t)] at hpc
    have hlam_t : lam * t ≤ 1 / 2 := calc
      lam * t ≤ lam * (1 / (2 * lam)) :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hlam.le
      _ = 1 / 2 := by field_simp [hlam.ne']
    nlinarith
  have hnot_kkt : ¬ ∃ (lam : ℝ) (v : Fin 1 → ℝ) (u w : Fin 2 → ℝ),
      P.IsBilevelKKT 0 1 lam v u w := by
    rintro ⟨lam, v, u, w, -, -, hv_nn, -, -, -, -, -, -, hstat⟩
    have hd_F : HasFDerivAt P.upperObj
        (-ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) :=
      hasFDerivAt_fst.fun_neg.fun_sub hasFDerivAt_snd
    have hd_g0 : HasFDerivAt (fun p : ℝ × ℝ ↦ P.lowerIneq 0 p)
        (-ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) := hasFDerivAt_snd.fun_neg
    have hdx := DFunLike.congr_fun hstat (1, 0)
    simp only [Fin.sum_univ_two, Fin.isValue, Fin.sum_univ_one, add_apply, smul_apply, smul_eq_mul,
      hd_F.fderiv, hd_g0.fderiv, hd_g1.fderiv, hd_G0.fderiv, sub_apply, neg_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply] at hdx
    linarith [hv_nn 0]
  exact ⟨P, hfeas₀, hmin_bi, hmin_llvf, hlmfcq, humfcq, hnot_calm, hnot_kkt⟩

end Witnesses

end Optimization.Bilevel
