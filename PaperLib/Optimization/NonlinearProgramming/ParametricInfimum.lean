/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Parametric Infimum Continuity and Upper Hemicontinuity of Solution Sets

This module develops **Bonnans–Shapiro Proposition 4.4** (stability of parametric optimization
problems under pointwise inf-compactness) in full point-set topological generality on arbitrary
universe-polymorphic topological spaces `X` and `Y`, proved strictly under standard Lean axioms:

1. **Parametric optimal value and solution multifunction**:
   `Optimization.parametricVal`, `Optimization.parametricSolSet`,
   `Optimization.parametricSublevel`, and basic attainment and compactness lemmas
   (`parametricVal_le_of_mem`, `le_parametricVal_of_forall_le`,
   `exists_mem_parametricSolSet_of_isCompact`, `nonempty_parametricSolSet_of_isCompact`,
   `isCompact_parametricSolSet_of_isCompact`, `eq_parametricVal_of_mem_parametricSolSet`,
   `mem_parametricSolSet_iff_eq_parametricVal`).
2. **Closed-graph multifunctions, sublevel sets, inf-compactness, and local feasibility**:
   `Optimization.IsClosedMultifunctionOn`, `Optimization.IsClosedMultifunction`,
   `Optimization.HasClosedGraphOn`, `Optimization.HasClosedGraph`,
   `Optimization.HasInfCompactnessWithinAt`, `Optimization.HasInfCompactnessAt`,
   `Optimization.HasOptSetLscWithinAt`, and `Optimization.HasOptSetLscAt`.
3. **Bonnans–Shapiro Proposition 4.4**:
   - `Optimization.nonempty_parametricSolSet_of_hasInfCompactnessWithinAt` and
     `Optimization.isCompact_parametricSolSet_of_hasInfCompactnessWithinAt`.
   - `Optimization.upperSemicontinuousWithinAt_parametricVal` and
     `Optimization.lowerSemicontinuousWithinAt_parametricVal`.
   - `Optimization.continuousWithinAt_parametricVal` and `Optimization.continuousAt_parametricVal`.
   - `Optimization.upperHemicontinuousWithinAt_parametricSolSet` and
     `Optimization.upperHemicontinuousAt_parametricSolSet`.
4. **Constant compact feasible sets, metric thickening, and singleton selection**:
   - `Optimization.hasInfCompactnessWithinAt_const_compact`,
     `Optimization.continuousOn_parametricVal_const_compact`,
     `Optimization.continuous_parametricVal_const_compact`,
     `Optimization.upperHemicontinuousOn_parametricSolSet_const_compact`, and
     `Optimization.upperHemicontinuous_parametricSolSet_const_compact`.
   - `Optimization.eventually_subset_thickening_of_upperHemicontinuousWithinAt` and
     `Optimization.tendsto_of_upperHemicontinuousWithinAt_singleton`.
5. **Non-vacuity and sharpness witnesses**:
   - `Optimization.parametricInfimum_quadratic_Icc_witness`: `f x y = (x - y) ^ 2` on `[-1, 1]`.
   - `Optimization.parametricInfimum_hyperbola_counterexample`: `f x y = (x * y - 1) ^ 2` on `ℝ`,
     showing `parametricVal` jumps from `1` at `0` to `0` for `x ≠ 0` when inf-compactness fails.

## Main declarations

- `Optimization.parametricVal`, `Optimization.parametricSolSet`,
  `Optimization.parametricSublevel`.
- `Optimization.IsClosedMultifunctionOn`, `Optimization.IsClosedMultifunction`,
  `Optimization.HasClosedGraphOn`, `Optimization.HasClosedGraph`.
- `Optimization.HasInfCompactnessWithinAt`, `Optimization.HasInfCompactnessAt`,
  `Optimization.HasOptSetLscWithinAt`, `Optimization.HasOptSetLscAt`.
- `Optimization.upperSemicontinuousWithinAt_parametricVal`,
  `Optimization.lowerSemicontinuousWithinAt_parametricVal`,
  `Optimization.continuousWithinAt_parametricVal`,
  `Optimization.continuousAt_parametricVal`,
  `Optimization.upperHemicontinuousWithinAt_parametricSolSet`,
  `Optimization.upperHemicontinuousAt_parametricSolSet`.
- `Optimization.hasInfCompactnessWithinAt_const_compact`,
  `Optimization.continuousOn_parametricVal_const_compact`,
  `Optimization.continuous_parametricVal_const_compact`,
  `Optimization.upperHemicontinuousOn_parametricSolSet_const_compact`,
  `Optimization.upperHemicontinuous_parametricSolSet_const_compact`,
  `Optimization.eventually_subset_thickening_of_upperHemicontinuousWithinAt`,
  `Optimization.tendsto_of_upperHemicontinuousWithinAt_singleton`.
- `Optimization.parametricInfimum_quadratic_Icc_witness`,
  `Optimization.parametricInfimum_hyperbola_counterexample`.

Following J. F. Bonnans and A. Shapiro, *Perturbation Analysis of Optimization
Problems* (Springer, 2000), Proposition 4.4:

- `\label{def:nlp_parametric_val_sol}`: `parametricVal`, `parametricSolSet`,
  `parametricSublevel`, `parametricVal_le_of_mem`, `le_parametricVal_of_forall_le`,
  `exists_mem_parametricSolSet_of_isCompact`, `nonempty_parametricSolSet_of_isCompact`,
  `isCompact_parametricSolSet_of_isCompact`, `eq_parametricVal_of_mem_parametricSolSet`,
  `mem_parametricSolSet_iff_eq_parametricVal`.
- `\label{def:nlp_bonnans_shapiro_hyp}`: `IsClosedMultifunctionOn`, `IsClosedMultifunction`,
  `HasClosedGraphOn`, `HasClosedGraph`, `HasInfCompactnessWithinAt`, `HasInfCompactnessAt`,
  `HasOptSetLscWithinAt`, `HasOptSetLscAt`.
- `\label{prop:nlp_closed_graph_lsc}`: `IsClosedMultifunctionOn.hasClosedGraphOn`,
  `IsClosedMultifunction.hasClosedGraphOn`, `isClosedMultifunction_const`,
  `isClosedMultifunctionOn_const`, `hasClosedGraphOn_const`, `HasClosedGraphOn.isClosed_fiber`,
  `hasOptSetLscWithinAt_of_lowerHemicontinuousWithinAt`, `hasOptSetLscWithinAt_const`.
- `\label{thm:nlp_bonnans_shapiro}`: `nonempty_parametricSolSet_of_hasInfCompactnessWithinAt`,
  `isCompact_parametricSolSet_of_hasInfCompactnessWithinAt`,
  `upperSemicontinuousWithinAt_parametricVal`, `lowerSemicontinuousWithinAt_parametricVal`,
  `continuousWithinAt_parametricVal`, `continuousAt_parametricVal`,
  `upperHemicontinuousWithinAt_parametricSolSet`, `upperHemicontinuousAt_parametricSolSet`.
- `\label{cor:nlp_const_compact_bridge}`: `hasInfCompactnessWithinAt_const_compact`,
  `continuousOn_parametricVal_const_compact`, `continuous_parametricVal_const_compact`,
  `upperHemicontinuousOn_parametricSolSet_const_compact`,
  `upperHemicontinuous_parametricSolSet_const_compact`,
  `eventually_subset_thickening_of_upperHemicontinuousWithinAt`,
  `tendsto_of_upperHemicontinuousWithinAt_singleton`.
- `\label{prop:nlp_parametric_inf_witnesses}`: `parametricInfimum_quadratic_Icc_witness`,
  `parametricInfimum_hyperbola_counterexample`.
-/

public section

open Filter Set
open scoped Topology

namespace Optimization

/-! ### 1. Parametric Optimal Value and Solution Multifunction -/

section ParametricValSol

variable {X Y : Type*}

/-- The optimal value function `x ↦ inf_{y ∈ Φ x} f x y` of a parametric optimization problem. -/
noncomputable def parametricVal (Φ : X → Set Y) (f : X → Y → ℝ) (x : X) : ℝ :=
  sInf (f x '' Φ x)

/-- Definitional unfolding of `parametricVal`. -/
theorem parametricVal_def (Φ : X → Set Y) (f : X → Y → ℝ) :
    parametricVal Φ f = fun x ↦ sInf (f x '' Φ x) := by rfl

@[simp, grind =]
theorem parametricVal_apply (Φ : X → Set Y) (f : X → Y → ℝ) (x : X) :
    parametricVal Φ f x = sInf (f x '' Φ x) := by rfl

/-- The optimal solution multifunction `x ↦ argmin_{y ∈ Φ x} f x y`. -/
def parametricSolSet (Φ : X → Set Y) (f : X → Y → ℝ) (x : X) : Set Y :=
  {y ∈ Φ x | IsMinOn (f x) (Φ x) y}

/-- Definitional unfolding of `parametricSolSet`. -/
theorem parametricSolSet_def (Φ : X → Set Y) (f : X → Y → ℝ) (x : X) :
    parametricSolSet Φ f x = {y ∈ Φ x | IsMinOn (f x) (Φ x) y} := by rfl

@[simp, grind =]
theorem mem_parametricSolSet_iff {Φ : X → Set Y} {f : X → Y → ℝ} {x : X} {y : Y} :
    y ∈ parametricSolSet Φ f x ↔ y ∈ Φ x ∧ IsMinOn (f x) (Φ x) y := by rfl

/-- Every optimal solution at `x` belongs to the feasible set `Φ x`. -/
theorem parametricSolSet_subset (Φ : X → Set Y) (f : X → Y → ℝ) (x : X) :
    parametricSolSet Φ f x ⊆ Φ x :=
  fun _ hy ↦ hy.1

/-- The feasible sublevel set `{y ∈ Φ x | f x y ≤ α}` at parameter `x` and level `α`. -/
def parametricSublevel (Φ : X → Set Y) (f : X → Y → ℝ) (α : ℝ) (x : X) : Set Y :=
  {y ∈ Φ x | f x y ≤ α}

/-- Definitional unfolding of `parametricSublevel`. -/
theorem parametricSublevel_def (Φ : X → Set Y) (f : X → Y → ℝ) (α : ℝ) (x : X) :
    parametricSublevel Φ f α x = {y ∈ Φ x | f x y ≤ α} := by rfl

@[simp, grind =]
theorem mem_parametricSublevel_iff {Φ : X → Set Y} {f : X → Y → ℝ} {α : ℝ} {x : X} {y : Y} :
    y ∈ parametricSublevel Φ f α x ↔ y ∈ Φ x ∧ f x y ≤ α := by rfl

/-- If `f x` is bounded below on `Φ x`, then `parametricVal Φ f x ≤ f x y` for any `y ∈ Φ x`. -/
theorem parametricVal_le_of_mem {Φ : X → Set Y} {f : X → Y → ℝ} {x : X} {y : Y}
    (hbdd : BddBelow (f x '' Φ x)) (hy : y ∈ Φ x) :
    parametricVal Φ f x ≤ f x y :=
  csInf_le hbdd ⟨y, hy, rfl⟩

/-- If `Φ x` is nonempty and `c ≤ f x y` for every `y ∈ Φ x`, then `c ≤ parametricVal Φ f x`. -/
theorem le_parametricVal_of_forall_le {Φ : X → Set Y} {f : X → Y → ℝ} {x : X} {c : ℝ}
    (hne : (Φ x).Nonempty) (hc : ∀ y ∈ Φ x, c ≤ f x y) :
    c ≤ parametricVal Φ f x :=
  le_csInf (hne.image (f x)) (by rintro _ ⟨y, hy, rfl⟩; exact hc y hy)

/-- Every optimal solution achieves the optimal value `parametricVal Φ f x`. -/
theorem eq_parametricVal_of_mem_parametricSolSet {Φ : X → Set Y} {f : X → Y → ℝ} {x : X} {y : Y}
    (hy : y ∈ parametricSolSet Φ f x) :
    f x y = parametricVal Φ f x := by
  have hmem : y ∈ Φ x := hy.1
  have hmin : IsMinOn (f x) (Φ x) y := hy.2
  have hbdd : BddBelow (f x '' Φ x) := ⟨f x y, by rintro _ ⟨z, hz, rfl⟩; exact hmin hz⟩
  exact le_antisymm
    (le_parametricVal_of_forall_le ⟨y, hmem⟩ fun z hz ↦ hmin hz)
    (parametricVal_le_of_mem hbdd hmem)

/-- Under a lower bound on `f x '' Φ x`, `y` is optimal iff `y ∈ Φ x` and
`f x y = parametricVal Φ f x`. -/
theorem mem_parametricSolSet_iff_eq_parametricVal {Φ : X → Set Y} {f : X → Y → ℝ} {x : X} {y : Y}
    (hbdd : BddBelow (f x '' Φ x)) :
    y ∈ parametricSolSet Φ f x ↔ y ∈ Φ x ∧ f x y = parametricVal Φ f x := by
  refine ⟨fun hy ↦ ⟨hy.1, eq_parametricVal_of_mem_parametricSolSet hy⟩, ?_⟩
  rintro ⟨hy, heq⟩
  exact ⟨hy, fun z hz ↦ heq.le.trans (parametricVal_le_of_mem hbdd hz)⟩

/-- If `y ∈ Φ x` achieves `f x y ≤ parametricVal Φ f x` and `f x '' Φ x` is bounded below,
then `y ∈ parametricSolSet Φ f x`. -/
theorem mem_parametricSolSet_of_le_parametricVal {Φ : X → Set Y} {f : X → Y → ℝ} {x : X} {y : Y}
    (hbdd : BddBelow (f x '' Φ x)) (hy : y ∈ Φ x) (hle : f x y ≤ parametricVal Φ f x) :
    y ∈ parametricSolSet Φ f x :=
  (mem_parametricSolSet_iff_eq_parametricVal hbdd).mpr
    ⟨hy, le_antisymm hle (parametricVal_le_of_mem hbdd hy)⟩

/-- Whenever `parametricSublevel Φ f α x` is nonempty, every optimal solution at `x` lies in
`parametricSublevel Φ f α x`. -/
theorem parametricSolSet_subset_parametricSublevel {Φ : X → Set Y} {f : X → Y → ℝ} {α : ℝ}
    {x : X} (hne : (parametricSublevel Φ f α x).Nonempty) :
    parametricSolSet Φ f x ⊆ parametricSublevel Φ f α x := by
  rcases hne with ⟨y₀, hy₀Φ, hy₀le⟩
  exact fun _ hy ↦ ⟨hy.1, (hy.2 hy₀Φ).trans hy₀le⟩

end ParametricValSol

section CompactAttainment

variable {X Y : Type*} [TopologicalSpace Y]

/-- A continuous objective on a nonempty compact feasible set `Φ x` attains its minimum. -/
theorem exists_mem_parametricSolSet_of_isCompact {Φ : X → Set Y} {f : X → Y → ℝ} {x : X}
    (hK : IsCompact (Φ x)) (hne : (Φ x).Nonempty) (hf : ContinuousOn (f x) (Φ x)) :
    ∃ y, y ∈ parametricSolSet Φ f x := by
  rcases hK.exists_isMinOn hne hf with ⟨y, hy, hmin⟩
  exact ⟨y, hy, hmin⟩

/-- The solution set `parametricSolSet Φ f x` is nonempty whenever `Φ x` is nonempty, compact,
and `f x` is continuous on `Φ x`. -/
theorem nonempty_parametricSolSet_of_isCompact {Φ : X → Set Y} {f : X → Y → ℝ} {x : X}
    (hK : IsCompact (Φ x)) (hne : (Φ x).Nonempty) (hf : ContinuousOn (f x) (Φ x)) :
    (parametricSolSet Φ f x).Nonempty :=
  exists_mem_parametricSolSet_of_isCompact hK hne hf

/-- The solution set `parametricSolSet Φ f x` is compact whenever `Φ x` is compact and `f x` is
continuous on `Φ x`. -/
theorem isCompact_parametricSolSet_of_isCompact {Φ : X → Set Y} {f : X → Y → ℝ} {x : X}
    (hK : IsCompact (Φ x)) (hf : ContinuousOn (f x) (Φ x)) :
    IsCompact (parametricSolSet Φ f x) := by
  have hbdd : BddBelow (f x '' Φ x) := hf.lowerSemicontinuousOn.bddBelow_of_isCompact hK
  have heq : parametricSolSet Φ f x = Φ x ∩ (f x) ⁻¹' Iic (parametricVal Φ f x) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_Iic]
    refine ⟨fun hy ↦ ⟨hy.1, (eq_parametricVal_of_mem_parametricSolSet hy).le⟩, ?_⟩
    rintro ⟨hy, hle⟩
    exact mem_parametricSolSet_of_le_parametricVal hbdd hy hle
  rw [heq]
  exact hf.lowerSemicontinuousOn.isCompact_inter_preimage_Iic hK (parametricVal Φ f x)

end CompactAttainment

/-! ### 2. Closed-Graph Multifunctions, Inf-Compactness, and Local Feasibility -/

section BonnansShapiroDefs

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A multifunction `Φ : X → Set Y` has globally closed graph restricted to `D : Set X` when
`{(x, y) | x ∈ D ∧ y ∈ Φ x}` is closed in `X × Y`. -/
def IsClosedMultifunctionOn (D : Set X) (Φ : X → Set Y) : Prop :=
  IsClosed {p : X × Y | p.1 ∈ D ∧ p.2 ∈ Φ p.1}

/-- Definitional unfolding of `IsClosedMultifunctionOn`. -/
theorem isClosedMultifunctionOn_def (D : Set X) (Φ : X → Set Y) :
    IsClosedMultifunctionOn D Φ = IsClosed {p : X × Y | p.1 ∈ D ∧ p.2 ∈ Φ p.1} := by rfl

/-- Equivalence characterization of `IsClosedMultifunctionOn`. -/
theorem isClosedMultifunctionOn_iff {D : Set X} {Φ : X → Set Y} :
    IsClosedMultifunctionOn D Φ ↔ IsClosed {p : X × Y | p.1 ∈ D ∧ p.2 ∈ Φ p.1} := by rfl

/-- A multifunction `Φ : X → Set Y` is closed when its graph `{(x, y) | y ∈ Φ x}` is closed
in `X × Y`. -/
def IsClosedMultifunction (Φ : X → Set Y) : Prop :=
  IsClosed {p : X × Y | p.2 ∈ Φ p.1}

/-- Definitional unfolding of `IsClosedMultifunction`. -/
theorem isClosedMultifunction_def (Φ : X → Set Y) :
    IsClosedMultifunction Φ = IsClosed {p : X × Y | p.2 ∈ Φ p.1} := by rfl

/-- Equivalence characterization of `IsClosedMultifunction`. -/
theorem isClosedMultifunction_iff {Φ : X → Set Y} :
    IsClosedMultifunction Φ ↔ IsClosed {p : X × Y | p.2 ∈ Φ p.1} := by rfl

/-- A multifunction `Φ : X → Set Y` has relatively closed graph over `D : Set X` when every
cluster point `(x, y)` of the restricted graph with `x ∈ D` satisfies `y ∈ Φ x`. This holds
for constant closed sets over an arbitrary (not necessarily closed) domain `D`. -/
def HasClosedGraphOn (D : Set X) (Φ : X → Set Y) : Prop :=
  ∀ x ∈ D, ∀ y : Y, (x, y) ∈ closure {p : X × Y | p.1 ∈ D ∧ p.2 ∈ Φ p.1} → y ∈ Φ x

/-- Definitional unfolding of `HasClosedGraphOn`. -/
theorem hasClosedGraphOn_def (D : Set X) (Φ : X → Set Y) :
    HasClosedGraphOn D Φ =
      (∀ x ∈ D, ∀ y : Y,
        (x, y) ∈ closure {p : X × Y | p.1 ∈ D ∧ p.2 ∈ Φ p.1} → y ∈ Φ x) := by rfl

/-- Equivalence characterization of `HasClosedGraphOn`. -/
theorem hasClosedGraphOn_iff {D : Set X} {Φ : X → Set Y} :
    HasClosedGraphOn D Φ ↔
      ∀ x ∈ D, ∀ y : Y,
        (x, y) ∈ closure {p : X × Y | p.1 ∈ D ∧ p.2 ∈ Φ p.1} → y ∈ Φ x := by rfl

/-- A multifunction `Φ : X → Set Y` has closed graph on all of `X`. -/
def HasClosedGraph (Φ : X → Set Y) : Prop :=
  HasClosedGraphOn univ Φ

/-- Definitional unfolding of `HasClosedGraph`. -/
theorem hasClosedGraph_def (Φ : X → Set Y) :
    HasClosedGraph Φ = HasClosedGraphOn univ Φ := by rfl

@[simp, grind =]
theorem hasClosedGraph_iff {Φ : X → Set Y} :
    HasClosedGraph Φ ↔ IsClosedMultifunction Φ := by
  rw [hasClosedGraph_def, hasClosedGraphOn_iff, isClosedMultifunction_iff,
    ← closure_subset_iff_isClosed]
  have hset : {p : X × Y | p.1 ∈ (univ : Set X) ∧ p.2 ∈ Φ p.1} = {p : X × Y | p.2 ∈ Φ p.1} := by
    ext p; simp
  rw [hset]
  exact ⟨fun h ⟨x, y⟩ hp ↦ h x (mem_univ x) y hp, fun h x _ y hp ↦ h hp⟩

/-- Global closedness of the restricted graph implies relative closedness over `D`. -/
theorem IsClosedMultifunctionOn.hasClosedGraphOn {D : Set X} {Φ : X → Set Y}
    (h : IsClosedMultifunctionOn D Φ) : HasClosedGraphOn D Φ := by
  intro x _ y hcl
  rw [h.closure_eq] at hcl
  exact hcl.2

/-- A globally closed multifunction has relatively closed graph over every domain `D`. -/
theorem IsClosedMultifunction.hasClosedGraphOn {Φ : X → Set Y}
    (h : IsClosedMultifunction Φ) (D : Set X) : HasClosedGraphOn D Φ := by
  intro x _ y hcl
  have hsub : {p : X × Y | p.1 ∈ D ∧ p.2 ∈ Φ p.1} ⊆ {p : X × Y | p.2 ∈ Φ p.1} :=
    fun _ hp ↦ hp.2
  have hcl' : (x, y) ∈ closure {p : X × Y | p.2 ∈ Φ p.1} := closure_mono hsub hcl
  rw [h.closure_eq] at hcl'
  exact hcl'

/-- A constant closed-valued multifunction is globally closed. -/
theorem isClosedMultifunction_const {K : Set Y} (hK : IsClosed K) :
    IsClosedMultifunction (fun _ : X ↦ K) := by
  rw [isClosedMultifunction_iff]
  exact hK.preimage continuous_snd

/-- A constant closed-valued multifunction over a closed domain `D` satisfies
`IsClosedMultifunctionOn`. -/
theorem isClosedMultifunctionOn_const {D : Set X} {K : Set Y}
    (hD : IsClosed D) (hK : IsClosed K) :
    IsClosedMultifunctionOn D (fun _ : X ↦ K) := by
  rw [isClosedMultifunctionOn_iff]
  exact hD.prod hK

/-- A constant closed-valued multifunction has relatively closed graph over any domain `D`
(without requiring `D` to be closed). -/
theorem hasClosedGraphOn_const (D : Set X) {K : Set Y} (hK : IsClosed K) :
    HasClosedGraphOn D (fun _ : X ↦ K) :=
  (isClosedMultifunction_const hK).hasClosedGraphOn D

/-- Every fiber `Φ x` (`x ∈ D`) of a multifunction with relatively closed graph over `D` is
closed in `Y`. -/
theorem HasClosedGraphOn.isClosed_fiber {D : Set X} {Φ : X → Set Y}
    (hΦ : HasClosedGraphOn D Φ) {x : X} (hx : x ∈ D) :
    IsClosed (Φ x) := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  apply hΦ x hx y
  rw [mem_closure_iff_nhds] at hy ⊢
  intro U hU
  rcases mem_nhds_prod_iff.mp hU with ⟨U₁, hU₁, U₂, hU₂, hsub⟩
  rcases hy U₂ hU₂ with ⟨z, hzU₂, hzΦ⟩
  exact ⟨(x, z), hsub ⟨mem_of_mem_nhds hU₁, hzU₂⟩, hx, hzΦ⟩

/-- Pointwise inf-compactness within `D` at `xBar` (Bonnans–Shapiro condition (3)): there exist
`α : ℝ` and a compact set `C ⊆ Y` such that eventually for `x ∈ 𝓝[D] xBar`, the sublevel set
`{y ∈ Φ x | f x y ≤ α}` is nonempty and contained in `C`. -/
def HasInfCompactnessWithinAt (D : Set X) (Φ : X → Set Y) (f : X → Y → ℝ) (xBar : X) : Prop :=
  ∃ (α : ℝ) (C : Set Y), IsCompact C ∧
    ∀ᶠ x in 𝓝[D] xBar, (parametricSublevel Φ f α x).Nonempty ∧
      parametricSublevel Φ f α x ⊆ C

/-- Definitional unfolding of `HasInfCompactnessWithinAt`. -/
theorem hasInfCompactnessWithinAt_def (D : Set X) (Φ : X → Set Y) (f : X → Y → ℝ) (xBar : X) :
    HasInfCompactnessWithinAt D Φ f xBar =
      (∃ (α : ℝ) (C : Set Y), IsCompact C ∧
        ∀ᶠ x in 𝓝[D] xBar, (parametricSublevel Φ f α x).Nonempty ∧
          parametricSublevel Φ f α x ⊆ C) := by rfl

/-- Equivalence characterization of `HasInfCompactnessWithinAt`. -/
theorem hasInfCompactnessWithinAt_iff {D : Set X} {Φ : X → Set Y} {f : X → Y → ℝ} {xBar : X} :
    HasInfCompactnessWithinAt D Φ f xBar ↔
      ∃ (α : ℝ) (C : Set Y), IsCompact C ∧
        ∀ᶠ x in 𝓝[D] xBar, (parametricSublevel Φ f α x).Nonempty ∧
          parametricSublevel Φ f α x ⊆ C := by rfl

/-- Unconstrained pointwise inf-compactness at `xBar` (`D = univ`). -/
def HasInfCompactnessAt (Φ : X → Set Y) (f : X → Y → ℝ) (xBar : X) : Prop :=
  HasInfCompactnessWithinAt univ Φ f xBar

/-- Definitional unfolding of `HasInfCompactnessAt`. -/
theorem hasInfCompactnessAt_def (Φ : X → Set Y) (f : X → Y → ℝ) (xBar : X) :
    HasInfCompactnessAt Φ f xBar = HasInfCompactnessWithinAt univ Φ f xBar := by rfl

/-- Equivalence characterization of `HasInfCompactnessAt`. -/
theorem hasInfCompactnessAt_iff {Φ : X → Set Y} {f : X → Y → ℝ} {xBar : X} :
    HasInfCompactnessAt Φ f xBar ↔
      ∃ (α : ℝ) (C : Set Y), IsCompact C ∧
        ∀ᶠ x in 𝓝 xBar, (parametricSublevel Φ f α x).Nonempty ∧
          parametricSublevel Φ f α x ⊆ C := by
  simp only [hasInfCompactnessAt_def, hasInfCompactnessWithinAt_iff, nhdsWithin_univ]

/-- Local feasibility near the optimal solution set at `xBar` within `D` (Bonnans–Shapiro
condition (4)): for every neighborhood `V` of `parametricSolSet Φ f xBar`, `V ∩ Φ x` is
eventually nonempty for `x ∈ 𝓝[D] xBar`. -/
def HasOptSetLscWithinAt (D : Set X) (Φ : X → Set Y) (f : X → Y → ℝ) (xBar : X) : Prop :=
  ∀ V ∈ 𝓝ˢ (parametricSolSet Φ f xBar), ∀ᶠ x in 𝓝[D] xBar, (V ∩ Φ x).Nonempty

/-- Definitional unfolding of `HasOptSetLscWithinAt`. -/
theorem hasOptSetLscWithinAt_def (D : Set X) (Φ : X → Set Y) (f : X → Y → ℝ) (xBar : X) :
    HasOptSetLscWithinAt D Φ f xBar =
      (∀ V ∈ 𝓝ˢ (parametricSolSet Φ f xBar),
        ∀ᶠ x in 𝓝[D] xBar, (V ∩ Φ x).Nonempty) := by rfl

/-- Equivalence characterization of `HasOptSetLscWithinAt`. -/
theorem hasOptSetLscWithinAt_iff {D : Set X} {Φ : X → Set Y} {f : X → Y → ℝ} {xBar : X} :
    HasOptSetLscWithinAt D Φ f xBar ↔
      ∀ V ∈ 𝓝ˢ (parametricSolSet Φ f xBar),
        ∀ᶠ x in 𝓝[D] xBar, (V ∩ Φ x).Nonempty := by rfl

/-- Equivalent formulation of `HasOptSetLscWithinAt` using open supersets of
`parametricSolSet Φ f xBar`. -/
theorem hasOptSetLscWithinAt_iff_forall_isOpen {D : Set X} {Φ : X → Set Y} {f : X → Y → ℝ}
    {xBar : X} :
    HasOptSetLscWithinAt D Φ f xBar ↔
      ∀ U : Set Y, IsOpen U → parametricSolSet Φ f xBar ⊆ U →
        ∀ᶠ x in 𝓝[D] xBar, (U ∩ Φ x).Nonempty := by
  refine ⟨fun h U hU hsub ↦ h U (hU.mem_nhdsSet.mpr hsub), fun h V hV ↦ ?_⟩
  rcases mem_nhdsSet_iff_exists.mp hV with ⟨U, hUopen, hSsub, hUsub⟩
  filter_upwards [h U hUopen hSsub] with x ⟨y, hyU, hyΦ⟩
  exact ⟨y, hUsub hyU, hyΦ⟩

/-- Unconstrained local feasibility near the optimal solution set at `xBar` (`D = univ`). -/
def HasOptSetLscAt (Φ : X → Set Y) (f : X → Y → ℝ) (xBar : X) : Prop :=
  HasOptSetLscWithinAt univ Φ f xBar

/-- Definitional unfolding of `HasOptSetLscAt`. -/
theorem hasOptSetLscAt_def (Φ : X → Set Y) (f : X → Y → ℝ) (xBar : X) :
    HasOptSetLscAt Φ f xBar = HasOptSetLscWithinAt univ Φ f xBar := by rfl

/-- Equivalence characterization of `HasOptSetLscAt`. -/
theorem hasOptSetLscAt_iff {Φ : X → Set Y} {f : X → Y → ℝ} {xBar : X} :
    HasOptSetLscAt Φ f xBar ↔
      ∀ V ∈ 𝓝ˢ (parametricSolSet Φ f xBar), ∀ᶠ x in 𝓝 xBar, (V ∩ Φ x).Nonempty := by
  simp only [hasOptSetLscAt_def, hasOptSetLscWithinAt_iff, nhdsWithin_univ]

/-- Lower hemicontinuity of `Φ` within `D` at `xBar` implies `HasOptSetLscWithinAt` whenever
the solution set `parametricSolSet Φ f xBar` is nonempty. -/
theorem hasOptSetLscWithinAt_of_lowerHemicontinuousWithinAt {D : Set X} {Φ : X → Set Y}
    {f : X → Y → ℝ} {xBar : X}
    (hlhc : LowerHemicontinuousWithinAt Φ D xBar)
    (hne : (parametricSolSet Φ f xBar).Nonempty) :
    HasOptSetLscWithinAt D Φ f xBar := by
  rw [hasOptSetLscWithinAt_iff_forall_isOpen]
  intro U hU hsub
  rcases hne with ⟨y₀, hy₀⟩
  have hinter : (Φ xBar ∩ U).Nonempty := ⟨y₀, hy₀.1, hsub hy₀⟩
  filter_upwards [hlhc U ⟨hU, hinter⟩] with x hx
  rcases hx.2 with ⟨z, hzΦ, hzU⟩
  exact ⟨z, hzU, hzΦ⟩

/-- A constant feasible set `Φ x = K` satisfies `HasOptSetLscWithinAt` whenever the solution set
at `xBar` is nonempty. -/
theorem hasOptSetLscWithinAt_const {D : Set X} {K : Set Y} {f : X → Y → ℝ} {xBar : X}
    (hne : (parametricSolSet (fun _ : X ↦ K) f xBar).Nonempty) :
    HasOptSetLscWithinAt D (fun _ : X ↦ K) f xBar := by
  rw [hasOptSetLscWithinAt_iff_forall_isOpen]
  intro U _ hsub
  rcases hne with ⟨y₀, hy₀⟩
  exact Filter.Eventually.of_forall fun _ ↦ ⟨y₀, hsub hy₀, hy₀.1⟩

end BonnansShapiroDefs

/-! ### 3. Bonnans–Shapiro Proposition 4.4 -/

section BonnansShapiroMain

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Helper: under closed graph over `D`, `xBar ∈ D`, and `y ∉ Φ xBar`, there exist open
neighborhoods `U ∋ xBar` and `W ∋ y` such that no `x ∈ U ∩ D` has a point of `Φ x` in `W`. -/
private lemma exists_open_disjoint_graph_of_not_mem {D : Set X} {Φ : X → Set Y}
    (hΦ : HasClosedGraphOn D Φ) {xBar : X} (hxBar : xBar ∈ D) {y : Y} (hy : y ∉ Φ xBar) :
    ∃ U : Set X, IsOpen U ∧ xBar ∈ U ∧ ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧
      ∀ x ∈ U ∩ D, ∀ z ∈ W, z ∉ Φ x := by
  have hnotcl : (xBar, y) ∉ closure {p : X × Y | p.1 ∈ D ∧ p.2 ∈ Φ p.1} :=
    fun hcl ↦ hy (hΦ xBar hxBar y hcl)
  have hmem : {p : X × Y | p.1 ∈ D ∧ p.2 ∈ Φ p.1}ᶜ ∈ 𝓝 (xBar, y) := by
    rw [← mem_interior_iff_mem_nhds, interior_compl]
    exact hnotcl
  rcases mem_nhds_prod_iff'.mp hmem with ⟨U, W, hUopen, hxU, hWopen, hyW, hsub⟩
  refine ⟨U, hUopen, hxU, W, hWopen, hyW, fun x hx z hz hzΦ ↦ ?_⟩
  exact hsub (show (x, z) ∈ U ×ˢ W from ⟨hx.1, hz⟩) ⟨hx.2, hzΦ⟩

/-- Helper: continuity of `Function.uncurry f` on `D ×ˢ Y₀` at `(xBar, y)` gives open boxes
`(U, W)` where `f x z` stays inside any given open interval `I` containing `f xBar y`. -/
private lemma exists_open_box_of_continuousOn {D : Set X} {Y₀ : Set Y} {f : X → Y → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (D ×ˢ Y₀))
    {xBar : X} (hxBar : xBar ∈ D) {y : Y} (hy : y ∈ Y₀)
    {I : Set ℝ} (hIopen : IsOpen I) (hfI : f xBar y ∈ I) :
    ∃ U : Set X, IsOpen U ∧ xBar ∈ U ∧ ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧
      ∀ x ∈ U ∩ D, ∀ z ∈ W ∩ Y₀, f x z ∈ I := by
  have hcont : ContinuousWithinAt (Function.uncurry f) (D ×ˢ Y₀) (xBar, y) :=
    hf (xBar, y) ⟨hxBar, hy⟩
  have hpre : (Function.uncurry f) ⁻¹' I ∈ 𝓝[D ×ˢ Y₀] (xBar, y) :=
    hcont (hIopen.mem_nhds hfI)
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hpre
  rcases hpre with ⟨T, hT, hTsub⟩
  rcases mem_nhds_prod_iff'.mp hT with ⟨U, W, hUopen, hxU, hWopen, hyW, hUWsub⟩
  refine ⟨U, hUopen, hxU, W, hWopen, hyW, fun x hx z hz ↦ ?_⟩
  exact hTsub (show (x, z) ∈ T ∩ D ×ˢ Y₀ from ⟨hUWsub ⟨hx.1, hz.1⟩, ⟨hx.2, hz.2⟩⟩)

omit [TopologicalSpace X] in
/-- Helper: compact finite subcover extraction from a pointwise open cover on a compact set. -/
private lemma exists_finset_cover_of_pointwise {S : Set Y} (hS : IsCompact S)
    {P : S → Set Y → Prop}
    (hcov : ∀ y : S, ∃ W : Set Y, IsOpen W ∧ (y : Y) ∈ W ∧ P y W) :
    ∃ (W : S → Set Y) (t : Finset S),
      (∀ y : S, IsOpen (W y) ∧ P y (W y)) ∧ S ⊆ ⋃ y ∈ t, W y := by
  choose W hWopen hyW hP using hcov
  have hsub : S ⊆ ⋃ y : S, W y := fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hyW ⟨y, hy⟩⟩
  rcases hS.elim_finite_subcover W hWopen hsub with ⟨t, htcover⟩
  exact ⟨W, t, fun y ↦ ⟨hWopen y, hP y⟩, htcover⟩

/-- Helper: under `HasClosedGraphOn`, `ContinuousOn (uncurry f) (D ×ˢ Y₀)`, and inf-compactness
witness `(α, C)` with `C ⊆ Y₀`, the sublevel set `parametricSublevel Φ f α xBar` is compact. -/
private lemma isCompact_parametricSublevel_at {D : Set X} {Y₀ : Set Y} {Φ : X → Set Y}
    {f : X → Y → ℝ} {xBar : X} {α : ℝ} {C : Set Y}
    (hxBar : xBar ∈ D) (hC : IsCompact C) (hCY₀ : C ⊆ Y₀)
    (hf : ContinuousOn (Function.uncurry f) (D ×ˢ Y₀))
    (hΦ : HasClosedGraphOn D Φ)
    (hsub : parametricSublevel Φ f α xBar ⊆ C) :
    IsCompact (parametricSublevel Φ f α xBar) := by
  have hcontY : ContinuousOn (f xBar) Y₀ :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hxBar, hy⟩
  have hCΦ : IsCompact (C ∩ Φ xBar) := hC.inter_right (hΦ.isClosed_fiber hxBar)
  have hcontCΦ : ContinuousOn (f xBar) (C ∩ Φ xBar) :=
    (hcontY.mono hCY₀).mono inter_subset_left
  have heq : parametricSublevel Φ f α xBar = (C ∩ Φ xBar) ∩ (f xBar) ⁻¹' Iic α := by
    ext y
    simp only [mem_parametricSublevel_iff, mem_inter_iff, mem_preimage, mem_Iic]
    exact ⟨fun ⟨hyΦ, hle⟩ ↦ ⟨⟨hsub ⟨hyΦ, hle⟩, hyΦ⟩, hle⟩, fun ⟨⟨_, hyΦ⟩, hle⟩ ↦ ⟨hyΦ, hle⟩⟩
  rw [heq]
  exact hcontCΦ.lowerSemicontinuousOn.isCompact_inter_preimage_Iic hCΦ α

omit [TopologicalSpace X] in
/-- Helper: if `parametricSublevel Φ f α xBar` is nonempty and compact, and `f xBar` is continuous
on it, then `f xBar '' Φ xBar` is bounded below, and `parametricSolSet Φ f xBar` is nonempty and
compact. -/
private lemma solSet_compact_nonempty_of_sublevel {Φ : X → Set Y} {f : X → Y → ℝ}
    {xBar : X} {α : ℝ}
    (hKsub : IsCompact (parametricSublevel Φ f α xBar))
    (hnesub : (parametricSublevel Φ f α xBar).Nonempty)
    (hfsub : ContinuousOn (f xBar) (parametricSublevel Φ f α xBar)) :
    BddBelow (f xBar '' Φ xBar) ∧
      (parametricSolSet Φ f xBar).Nonempty ∧
      IsCompact (parametricSolSet Φ f xBar) := by
  rcases hKsub.exists_isMinOn hnesub hfsub with ⟨y₀, hy₀sub, hy₀min⟩
  have hy₀minΦ : IsMinOn (f xBar) (Φ xBar) y₀ := by
    intro y hyΦ
    by_cases hle : f xBar y ≤ α
    · exact hy₀min ⟨hyΦ, hle⟩
    · exact hy₀sub.2.trans (le_of_not_ge hle)
  have hbdd : BddBelow (f xBar '' Φ xBar) :=
    ⟨f xBar y₀, by rintro _ ⟨y, hy, rfl⟩; exact hy₀minΦ hy⟩
  have hsol_eq : parametricSolSet Φ f xBar =
      parametricSublevel Φ f α xBar ∩ (f xBar) ⁻¹' Iic (parametricVal Φ f xBar) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_Iic]
    refine ⟨fun hy ↦ ⟨parametricSolSet_subset_parametricSublevel hnesub hy,
      (eq_parametricVal_of_mem_parametricSolSet hy).le⟩, ?_⟩
    rintro ⟨hysub, hle⟩
    exact mem_parametricSolSet_of_le_parametricVal hbdd hysub.1 hle
  refine ⟨hbdd, ⟨y₀, hy₀sub.1, hy₀minΦ⟩, ?_⟩
  rw [hsol_eq]
  exact hfsub.lowerSemicontinuousOn.isCompact_inter_preimage_Iic hKsub (parametricVal Φ f xBar)

/-- Helper: extract sublevel nonemptiness, compactness, lower-boundedness, and solution-set
nonemptiness/compactness at `xBar` from an inf-compactness witness `(α, C)` with `C ⊆ Y₀`. -/
private lemma sublevel_solSet_data_at {D : Set X} {Y₀ : Set Y} {Φ : X → Set Y}
    {f : X → Y → ℝ} {xBar : X} {α : ℝ} {C : Set Y}
    (hxBar : xBar ∈ D) (hC : IsCompact C) (hCY₀ : C ⊆ Y₀)
    (hf : ContinuousOn (Function.uncurry f) (D ×ˢ Y₀))
    (hΦ : HasClosedGraphOn D Φ)
    (hev : ∀ᶠ x in 𝓝[D] xBar, (parametricSublevel Φ f α x).Nonempty ∧
      parametricSublevel Φ f α x ⊆ C) :
    (parametricSublevel Φ f α xBar).Nonempty ∧
      parametricSublevel Φ f α xBar ⊆ C ∧
      BddBelow (f xBar '' Φ xBar) ∧
      (parametricSolSet Φ f xBar).Nonempty ∧
      IsCompact (parametricSolSet Φ f xBar) := by
  have hat := hev.self_of_nhdsWithin hxBar
  have hKsub := isCompact_parametricSublevel_at hxBar hC hCY₀ hf hΦ hat.2
  have hfsub : ContinuousOn (f xBar) (parametricSublevel Φ f α xBar) :=
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hxBar, hy⟩).mono
      (hat.2.trans hCY₀)
  have hres := solSet_compact_nonempty_of_sublevel hKsub hat.1 hfsub
  exact ⟨hat.1, hat.2, hres.1, hres.2.1, hres.2.2⟩

/-- Under joint continuity on `D ×ˢ Y₀`, relative closedness of `Φ` over `D`, and pointwise
inf-compactness within `D` at `xBar ∈ D` (with compact witness `C ⊆ Y₀`), the optimal solution
set `parametricSolSet Φ f xBar` is nonempty. -/
theorem nonempty_parametricSolSet_of_hasInfCompactnessWithinAt {D : Set X} {Y₀ : Set Y}
    {Φ : X → Set Y} {f : X → Y → ℝ} {xBar : X}
    (hxBar : xBar ∈ D)
    (hf : ContinuousOn (Function.uncurry f) (D ×ˢ Y₀))
    (hΦ : HasClosedGraphOn D Φ)
    (hinf : ∃ (α : ℝ) (C : Set Y), IsCompact C ∧ C ⊆ Y₀ ∧
      ∀ᶠ x in 𝓝[D] xBar, (parametricSublevel Φ f α x).Nonempty ∧
        parametricSublevel Φ f α x ⊆ C) :
    (parametricSolSet Φ f xBar).Nonempty := by
  rcases hinf with ⟨α, C, hC, hCY₀, hev⟩
  exact (sublevel_solSet_data_at hxBar hC hCY₀ hf hΦ hev).2.2.2.1

/-- Under joint continuity on `D ×ˢ Y₀`, relative closedness of `Φ` over `D`, and pointwise
inf-compactness within `D` at `xBar ∈ D` (with compact witness `C ⊆ Y₀`), the optimal solution
set `parametricSolSet Φ f xBar` is compact. -/
theorem isCompact_parametricSolSet_of_hasInfCompactnessWithinAt {D : Set X} {Y₀ : Set Y}
    {Φ : X → Set Y} {f : X → Y → ℝ} {xBar : X}
    (hxBar : xBar ∈ D)
    (hf : ContinuousOn (Function.uncurry f) (D ×ˢ Y₀))
    (hΦ : HasClosedGraphOn D Φ)
    (hinf : ∃ (α : ℝ) (C : Set Y), IsCompact C ∧ C ⊆ Y₀ ∧
      ∀ᶠ x in 𝓝[D] xBar, (parametricSublevel Φ f α x).Nonempty ∧
        parametricSublevel Φ f α x ⊆ C) :
    IsCompact (parametricSolSet Φ f xBar) := by
  rcases hinf with ⟨α, C, hC, hCY₀, hev⟩
  exact (sublevel_solSet_data_at hxBar hC hCY₀ hf hΦ hev).2.2.2.2

/-- Upper semicontinuity of `parametricVal Φ f` within `D` at `xBar ∈ D` (first half of
Bonnans–Shapiro Proposition 4.4). -/
theorem upperSemicontinuousWithinAt_parametricVal {D : Set X} {Y₀ : Set Y}
    {Φ : X → Set Y} {f : X → Y → ℝ} {xBar : X}
    (hxBar : xBar ∈ D)
    (hΦY₀ : ∀ᶠ x in 𝓝[D] xBar, Φ x ⊆ Y₀)
    (hf : ContinuousOn (Function.uncurry f) (D ×ˢ Y₀))
    (hScomp : IsCompact (parametricSolSet Φ f xBar))
    (hbdd : ∀ᶠ x in 𝓝[D] xBar, BddBelow (f x '' Φ x))
    (hlsc : HasOptSetLscWithinAt D Φ f xBar) :
    UpperSemicontinuousWithinAt (parametricVal Φ f) D xBar := by
  rw [upperSemicontinuousWithinAt_iff]
  intro β hβ
  have hSY₀ : parametricSolSet Φ f xBar ⊆ Y₀ :=
    (parametricSolSet_subset Φ f xBar).trans (hΦY₀.self_of_nhdsWithin hxBar)
  have hcov : ∀ y : parametricSolSet Φ f xBar,
      ∃ W : Set Y, IsOpen W ∧ (y : Y) ∈ W ∧
        ∃ U : Set X, IsOpen U ∧ xBar ∈ U ∧
          ∀ x ∈ U ∩ D, ∀ z ∈ W ∩ Y₀, f x z < β := by
    intro y
    have hval : f xBar y < β := by rwa [eq_parametricVal_of_mem_parametricSolSet y.2]
    rcases exists_open_box_of_continuousOn hf hxBar (hSY₀ y.2) isOpen_Iio hval with
      ⟨U, hUopen, hxU, W, hWopen, hyW, hbox⟩
    exact ⟨W, hWopen, hyW, U, hUopen, hxU, hbox⟩
  rcases exists_finset_cover_of_pointwise hScomp hcov with ⟨W, t, hWprop, htcover⟩
  choose U hUopen hxU hbox using fun y ↦ (hWprop y).2
  let V : Set Y := ⋃ y ∈ t, W y
  have hVopen : IsOpen V := isOpen_biUnion fun y _ ↦ (hWprop y).1
  have hVnhds : V ∈ 𝓝ˢ (parametricSolSet Φ f xBar) := hVopen.mem_nhdsSet.mpr htcover
  let Ux : Set X := ⋂ y ∈ t, U y
  have hUxnhds : Ux ∈ 𝓝 xBar :=
    (isOpen_biInter_finset fun y _ ↦ hUopen y).mem_nhds (mem_iInter₂.mpr fun y _ ↦ hxU y)
  filter_upwards [nhdsWithin_le_nhds hUxnhds, self_mem_nhdsWithin, hΦY₀, hbdd, hlsc V hVnhds]
    with x hxUx hxD hxΦY₀ hxbdd ⟨z, hzV, hzΦ⟩
  rcases mem_iUnion₂.mp hzV with ⟨y, hyt, hzW⟩
  have hfz : f x z < β := hbox y x ⟨mem_iInter₂.mp hxUx y hyt, hxD⟩ z ⟨hzW, hxΦY₀ hzΦ⟩
  exact (parametricVal_le_of_mem hxbdd hzΦ).trans_lt hfz

/-- Helper: under joint continuity on `D ×ˢ Y₀`, relative closedness of `Φ` over `D`, and
inf-compactness `(α, C)` with `C ⊆ Y₀`, eventually for `x ∈ 𝓝[D] xBar` every point of `Φ x`
has `f x z > β` for any `β < parametricVal Φ f xBar`. -/
private lemma eventually_forall_gt_of_lt_parametricVal {D : Set X} {Y₀ : Set Y}
    {Φ : X → Set Y} {f : X → Y → ℝ} {xBar : X} {α : ℝ} {C : Set Y}
    (hxBar : xBar ∈ D)
    (hf : ContinuousOn (Function.uncurry f) (D ×ˢ Y₀))
    (hΦ : HasClosedGraphOn D Φ)
    (hC : IsCompact C) (hCY₀ : C ⊆ Y₀)
    (hev : ∀ᶠ x in 𝓝[D] xBar, (parametricSublevel Φ f α x).Nonempty ∧
      parametricSublevel Φ f α x ⊆ C)
    {β : ℝ} (hβ : β < parametricVal Φ f xBar) :
    ∀ᶠ x in 𝓝[D] xBar, ∀ z ∈ Φ x, β < f x z := by
  have hdata := sublevel_solSet_data_at hxBar hC hCY₀ hf hΦ hev
  have hbddBar : BddBelow (f xBar '' Φ xBar) := hdata.2.2.1
  have hval_le_α : parametricVal Φ f xBar ≤ α := by
    rcases hdata.1 with ⟨y₀, hy₀Φ, hy₀le⟩
    exact (parametricVal_le_of_mem hbddBar hy₀Φ).trans hy₀le
  have hβ_lt_α : β < α := hβ.trans_le hval_le_α
  have hcov : ∀ y : C,
      ∃ W : Set Y, IsOpen W ∧ (y : Y) ∈ W ∧
        ∃ U : Set X, IsOpen U ∧ xBar ∈ U ∧
          ∀ x ∈ U ∩ D, ∀ z ∈ W ∩ C, z ∈ Φ x → β < f x z := by
    intro y
    by_cases hyΦ : (y : Y) ∈ Φ xBar
    · have hfy : β < f xBar y := hβ.trans_le (parametricVal_le_of_mem hbddBar hyΦ)
      rcases exists_open_box_of_continuousOn hf hxBar (hCY₀ y.2) isOpen_Ioi hfy with
        ⟨U, hUopen, hxU, W, hWopen, hyW, hbox⟩
      exact ⟨W, hWopen, hyW, U, hUopen, hxU,
        fun x hx z hz _ ↦ hbox x hx z ⟨hz.1, hCY₀ hz.2⟩⟩
    · rcases exists_open_disjoint_graph_of_not_mem hΦ hxBar hyΦ with
        ⟨U, hUopen, hxU, W, hWopen, hyW, hdisj⟩
      exact ⟨W, hWopen, hyW, U, hUopen, hxU,
        fun x hx z hz hzΦ ↦ absurd hzΦ (hdisj x hx z hz.1)⟩
  rcases exists_finset_cover_of_pointwise hC hcov with ⟨W, t, hWprop, htcover⟩
  choose U hUopen hxU hbox using fun y ↦ (hWprop y).2
  let Ux : Set X := ⋂ y ∈ t, U y
  have hUxnhds : Ux ∈ 𝓝 xBar :=
    (isOpen_biInter_finset fun y _ ↦ hUopen y).mem_nhds (mem_iInter₂.mpr fun y _ ↦ hxU y)
  filter_upwards [nhdsWithin_le_nhds hUxnhds, self_mem_nhdsWithin, hev] with
    x hxUx hxD hxsub z hzΦ
  by_cases hle : f x z ≤ α
  · have hzC : z ∈ C := hxsub.2 ⟨hzΦ, hle⟩
    rcases mem_iUnion₂.mp (htcover hzC) with ⟨y, hyt, hzW⟩
    exact hbox y x ⟨mem_iInter₂.mp hxUx y hyt, hxD⟩ z ⟨hzW, hzC⟩ hzΦ
  · exact hβ_lt_α.trans (lt_of_not_ge hle)

/-- Lower semicontinuity of `parametricVal Φ f` within `D` at `xBar ∈ D` (second half of
Bonnans–Shapiro Proposition 4.4). -/
theorem lowerSemicontinuousWithinAt_parametricVal {D : Set X} {Y₀ : Set Y}
    {Φ : X → Set Y} {f : X → Y → ℝ} {xBar : X}
    (hxBar : xBar ∈ D)
    (hf : ContinuousOn (Function.uncurry f) (D ×ˢ Y₀))
    (hΦ : HasClosedGraphOn D Φ)
    (hinf : ∃ (α : ℝ) (C : Set Y), IsCompact C ∧ C ⊆ Y₀ ∧
      ∀ᶠ x in 𝓝[D] xBar, (parametricSublevel Φ f α x).Nonempty ∧
        parametricSublevel Φ f α x ⊆ C) :
    LowerSemicontinuousWithinAt (parametricVal Φ f) D xBar := by
  rcases hinf with ⟨α, C, hC, hCY₀, hev⟩
  rw [lowerSemicontinuousWithinAt_iff]
  intro β hβ
  have hβγ : β < (β + parametricVal Φ f xBar) / 2 := left_lt_add_div_two.mpr hβ
  have hγval : (β + parametricVal Φ f xBar) / 2 < parametricVal Φ f xBar :=
    add_div_two_lt_right.mpr hβ
  have hgt := eventually_forall_gt_of_lt_parametricVal hxBar hf hΦ hC hCY₀ hev hγval
  filter_upwards [hgt, hev] with x hxgt hxsub
  have hne : (Φ x).Nonempty := by
    rcases hxsub.1 with ⟨y, hyΦ, _⟩
    exact ⟨y, hyΦ⟩
  exact hβγ.trans_le (le_parametricVal_of_forall_le hne fun z hz ↦ (hxgt z hz).le)

/-- **Bonnans–Shapiro Proposition 4.4 (Value Continuity, Domain Version)**:
If `xBar ∈ D`, `f` is jointly continuous on `D ×ˢ Y₀`, `Φ` has relatively closed graph over `D`
with values in `Y₀` near `xBar`, pointwise inf-compactness holds within `D` at `xBar` with compact
witness `C ⊆ Y₀`, and `HasOptSetLscWithinAt D Φ f xBar` holds, then `parametricVal Φ f` is
continuous within `D` at `xBar`. -/
theorem continuousWithinAt_parametricVal {D : Set X} {Y₀ : Set Y}
    {Φ : X → Set Y} {f : X → Y → ℝ} {xBar : X}
    (hxBar : xBar ∈ D)
    (hΦY₀ : ∀ᶠ x in 𝓝[D] xBar, Φ x ⊆ Y₀)
    (hf : ContinuousOn (Function.uncurry f) (D ×ˢ Y₀))
    (hΦ : HasClosedGraphOn D Φ)
    (hinf : ∃ (α : ℝ) (C : Set Y), IsCompact C ∧ C ⊆ Y₀ ∧
      ∀ᶠ x in 𝓝[D] xBar, (parametricSublevel Φ f α x).Nonempty ∧
        parametricSublevel Φ f α x ⊆ C)
    (hlsc : HasOptSetLscWithinAt D Φ f xBar) :
    ContinuousWithinAt (parametricVal Φ f) D xBar := by
  rcases hinf with ⟨α, C, hC, hCY₀, hev⟩
  have hinf' : ∃ (α : ℝ) (C : Set Y), IsCompact C ∧ C ⊆ Y₀ ∧
      ∀ᶠ x in 𝓝[D] xBar, (parametricSublevel Φ f α x).Nonempty ∧
        parametricSublevel Φ f α x ⊆ C := ⟨α, C, hC, hCY₀, hev⟩
  have hlscVal := lowerSemicontinuousWithinAt_parametricVal hxBar hf hΦ hinf'
  have hbdd : ∀ᶠ x in 𝓝[D] xBar, BddBelow (f x '' Φ x) := by
    have hgt := eventually_forall_gt_of_lt_parametricVal hxBar hf hΦ hC hCY₀ hev
      (sub_one_lt (parametricVal Φ f xBar))
    filter_upwards [hgt] with x hxgt
    exact ⟨parametricVal Φ f xBar - 1, by rintro _ ⟨z, hz, rfl⟩; exact (hxgt z hz).le⟩
  have hScomp := isCompact_parametricSolSet_of_hasInfCompactnessWithinAt hxBar hf hΦ hinf'
  have huscVal := upperSemicontinuousWithinAt_parametricVal hxBar hΦY₀ hf hScomp hbdd hlsc
  exact continuousWithinAt_iff_lower_upperSemicontinuousWithinAt.mpr ⟨hlscVal, huscVal⟩

/-- **Bonnans–Shapiro Proposition 4.4 (Solution Upper Hemicontinuity, Domain Version)**:
Under the same hypotheses as `continuousWithinAt_parametricVal`, the optimal solution
multifunction `parametricSolSet Φ f` is upper hemicontinuous within `D` at `xBar`. -/
theorem upperHemicontinuousWithinAt_parametricSolSet {D : Set X} {Y₀ : Set Y}
    {Φ : X → Set Y} {f : X → Y → ℝ} {xBar : X}
    (hxBar : xBar ∈ D)
    (hΦY₀ : ∀ᶠ x in 𝓝[D] xBar, Φ x ⊆ Y₀)
    (hf : ContinuousOn (Function.uncurry f) (D ×ˢ Y₀))
    (hΦ : HasClosedGraphOn D Φ)
    (hinf : ∃ (α : ℝ) (C : Set Y), IsCompact C ∧ C ⊆ Y₀ ∧
      ∀ᶠ x in 𝓝[D] xBar, (parametricSublevel Φ f α x).Nonempty ∧
        parametricSublevel Φ f α x ⊆ C)
    (hlsc : HasOptSetLscWithinAt D Φ f xBar) :
    UpperHemicontinuousWithinAt (parametricSolSet Φ f) D xBar := by
  have hcontVal := continuousWithinAt_parametricVal hxBar hΦY₀ hf hΦ hinf hlsc
  rcases hinf with ⟨α, C, hC, hCY₀, hev⟩
  have hbddBar : BddBelow (f xBar '' Φ xBar) :=
    (sublevel_solSet_data_at hxBar hC hCY₀ hf hΦ hev).2.2.1
  rw [upperHemicontinuousWithinAt_iff_forall_isOpen]
  intro U hUopen hSsub
  have hCU : IsCompact (C \ U) := hC.diff hUopen
  have hcov : ∀ y : (C \ U : Set Y),
      ∃ W : Set Y, IsOpen W ∧ (y : Y) ∈ W ∧
        ∃ V : Set X, V ∈ 𝓝[D] xBar ∧
          ∀ x ∈ V, ∀ z ∈ W ∩ C, z ∉ parametricSolSet Φ f x := by
    intro y
    rcases y.2 with ⟨hyC, hyNotU⟩
    by_cases hyΦ : (y : Y) ∈ Φ xBar
    · have hyNotS : (y : Y) ∉ parametricSolSet Φ f xBar := fun hyS ↦ hyNotU (hSsub hyS)
      have hne : f xBar y ≠ parametricVal Φ f xBar := fun heq ↦
        hyNotS ((mem_parametricSolSet_iff_eq_parametricVal hbddBar).mpr ⟨hyΦ, heq⟩)
      have hgt : parametricVal Φ f xBar < f xBar y :=
        lt_of_le_of_ne (parametricVal_le_of_mem hbddBar hyΦ) hne.symm
      have hval_lt_m : parametricVal Φ f xBar < (parametricVal Φ f xBar + f xBar y) / 2 :=
        left_lt_add_div_two.mpr hgt
      have hm_lt_fy : (parametricVal Φ f xBar + f xBar y) / 2 < f xBar y :=
        add_div_two_lt_right.mpr hgt
      rcases exists_open_box_of_continuousOn hf hxBar (hCY₀ hyC) isOpen_Ioi hm_lt_fy with
        ⟨Ux, hUxopen, hxUx, W, hWopen, hyW, hbox⟩
      have hval_ev :
          ∀ᶠ x in 𝓝[D] xBar, parametricVal Φ f x < (parametricVal Φ f xBar + f xBar y) / 2 :=
        hcontVal.upperSemicontinuousWithinAt _ hval_lt_m
      have hV :
          {x | x ∈ Ux ∧ x ∈ D ∧
            parametricVal Φ f x < (parametricVal Φ f xBar + f xBar y) / 2} ∈ 𝓝[D] xBar := by
        filter_upwards [nhdsWithin_le_nhds (hUxopen.mem_nhds hxUx),
          self_mem_nhdsWithin, hval_ev] with x hx1 hx2 hx3
        exact ⟨hx1, hx2, hx3⟩
      refine ⟨W, hWopen, hyW, _, hV, fun x ⟨hx1, hx2, hx3⟩ z ⟨hzW, hzC⟩ hzS ↦ ?_⟩
      have hfz : (parametricVal Φ f xBar + f xBar y) / 2 < f x z :=
        hbox x ⟨hx1, hx2⟩ z ⟨hzW, hCY₀ hzC⟩
      have heq : f x z = parametricVal Φ f x := eq_parametricVal_of_mem_parametricSolSet hzS
      linarith
    · rcases exists_open_disjoint_graph_of_not_mem hΦ hxBar hyΦ with
        ⟨Ux, hUxopen, hxUx, W, hWopen, hyW, hdisj⟩
      have hV : Ux ∩ D ∈ 𝓝[D] xBar :=
        inter_mem (nhdsWithin_le_nhds (hUxopen.mem_nhds hxUx)) self_mem_nhdsWithin
      exact ⟨W, hWopen, hyW, Ux ∩ D, hV,
        fun x hx z ⟨hzW, _⟩ hzS ↦ hdisj x hx z hzW hzS.1⟩
  rcases exists_finset_cover_of_pointwise hCU hcov with ⟨W, t, hWprop, htcover⟩
  choose V hVnhds hnotS using fun y ↦ (hWprop y).2
  have hVinter : (⋂ y ∈ t, V y) ∈ 𝓝[D] xBar := (biInter_finset_mem t).mpr fun y _ ↦ hVnhds y
  filter_upwards [hVinter, hev] with x hxV hxsub z hzS
  have hzC : z ∈ C := hxsub.2 (parametricSolSet_subset_parametricSublevel hxsub.1 hzS)
  by_contra hzNotU
  rcases mem_iUnion₂.mp (htcover ⟨hzC, hzNotU⟩) with ⟨y, hyt, hzW⟩
  exact hnotS y x (mem_iInter₂.mp hxV y hyt) z ⟨hzW, hzC⟩ hzS

/-- **Bonnans–Shapiro Proposition 4.4 (Value Continuity, Global Version)**:
Unconstrained (`D = univ`, `Y₀ = univ`) continuity of `parametricVal Φ f` at `xBar`. -/
theorem continuousAt_parametricVal {Φ : X → Set Y} {f : X → Y → ℝ} {xBar : X}
    (hf : Continuous (Function.uncurry f))
    (hΦ : IsClosedMultifunction Φ)
    (hinf : HasInfCompactnessAt Φ f xBar)
    (hlsc : HasOptSetLscAt Φ f xBar) :
    ContinuousAt (parametricVal Φ f) xBar := by
  rw [← continuousWithinAt_univ]
  rcases hasInfCompactnessAt_iff.mp hinf with ⟨α, C, hC, hev⟩
  have hinf' : ∃ (α : ℝ) (C : Set Y), IsCompact C ∧ C ⊆ (univ : Set Y) ∧
      ∀ᶠ x in 𝓝[univ] xBar, (parametricSublevel Φ f α x).Nonempty ∧
        parametricSublevel Φ f α x ⊆ C := by
    refine ⟨α, C, hC, subset_univ C, ?_⟩
    simpa [nhdsWithin_univ] using hev
  exact continuousWithinAt_parametricVal (mem_univ xBar)
    (Filter.Eventually.of_forall fun _ ↦ subset_univ _)
    hf.continuousOn (hΦ.hasClosedGraphOn univ) hinf' hlsc

/-- **Bonnans–Shapiro Proposition 4.4 (Solution Upper Hemicontinuity, Global Version)**:
Unconstrained (`D = univ`, `Y₀ = univ`) upper hemicontinuity of `parametricSolSet Φ f` at
`xBar`. -/
theorem upperHemicontinuousAt_parametricSolSet {Φ : X → Set Y} {f : X → Y → ℝ} {xBar : X}
    (hf : Continuous (Function.uncurry f))
    (hΦ : IsClosedMultifunction Φ)
    (hinf : HasInfCompactnessAt Φ f xBar)
    (hlsc : HasOptSetLscAt Φ f xBar) :
    UpperHemicontinuousAt (parametricSolSet Φ f) xBar := by
  rw [← upperHemicontinuousWithinAt_univ_iff]
  rcases hasInfCompactnessAt_iff.mp hinf with ⟨α, C, hC, hev⟩
  have hinf' : ∃ (α : ℝ) (C : Set Y), IsCompact C ∧ C ⊆ (univ : Set Y) ∧
      ∀ᶠ x in 𝓝[univ] xBar, (parametricSublevel Φ f α x).Nonempty ∧
        parametricSublevel Φ f α x ⊆ C := by
    refine ⟨α, C, hC, subset_univ C, ?_⟩
    simpa [nhdsWithin_univ] using hev
  exact upperHemicontinuousWithinAt_parametricSolSet (mem_univ xBar)
    (Filter.Eventually.of_forall fun _ ↦ subset_univ _)
    hf.continuousOn (hΦ.hasClosedGraphOn univ) hinf' hlsc

end BonnansShapiroMain

/-! ### 4. Constant Compact Feasible Sets, Metric Thickening, and Singleton Selection -/

section ConstantCompactAndBridges

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- For a constant nonempty compact feasible set `K`, joint continuity of `f` on `D ×ˢ K`
automatically gives pointwise inf-compactness within `D` at every `xBar ∈ D`. -/
theorem hasInfCompactnessWithinAt_const_compact {D : Set X} {K : Set Y} {f : X → Y → ℝ}
    {xBar : X} (hxBar : xBar ∈ D) (hK : IsCompact K) (hKne : K.Nonempty)
    (hf : ContinuousOn (Function.uncurry f) (D ×ˢ K)) :
    HasInfCompactnessWithinAt D (fun _ : X ↦ K) f xBar := by
  have hcov : ∀ y : K,
      ∃ W : Set Y, IsOpen W ∧ (y : Y) ∈ W ∧
        ∃ U : Set X, IsOpen U ∧ xBar ∈ U ∧
          ∀ x ∈ U ∩ D, ∀ z ∈ W ∩ K, f x z < f xBar y + 1 := by
    intro y
    rcases exists_open_box_of_continuousOn hf hxBar y.2 isOpen_Iio (lt_add_one (f xBar y)) with
      ⟨U, hUopen, hxU, W, hWopen, hyW, hbox⟩
    exact ⟨W, hWopen, hyW, U, hUopen, hxU, hbox⟩
  rcases exists_finset_cover_of_pointwise hK hcov with ⟨W, t, hWprop, htcover⟩
  choose U hUopen hxU hbox using fun y ↦ (hWprop y).2
  have htne : t.Nonempty := by
    rcases hKne with ⟨y₀, hy₀⟩
    rcases mem_iUnion₂.mp (htcover hy₀) with ⟨y, hyt, _⟩
    exact ⟨y, hyt⟩
  let α : ℝ := t.sup' htne (fun y ↦ f xBar y + 1)
  refine ⟨α, K, hK, ?_⟩
  let Ux : Set X := ⋂ y ∈ t, U y
  have hUxnhds : Ux ∈ 𝓝 xBar :=
    (isOpen_biInter_finset fun y _ ↦ hUopen y).mem_nhds (mem_iInter₂.mpr fun y _ ↦ hxU y)
  filter_upwards [nhdsWithin_le_nhds hUxnhds, self_mem_nhdsWithin] with x hxUx hxD
  refine ⟨?_, fun _ hz ↦ hz.1⟩
  rcases hKne with ⟨z₀, hz₀⟩
  rcases mem_iUnion₂.mp (htcover hz₀) with ⟨y, hyt, hz₀W⟩
  have hfz₀ : f x z₀ < f xBar y + 1 :=
    hbox y x ⟨mem_iInter₂.mp hxUx y hyt, hxD⟩ z₀ ⟨hz₀W, hz₀⟩
  have hle : f xBar y + 1 ≤ α := Finset.le_sup' (f := fun y : K ↦ f xBar y + 1) hyt
  exact ⟨z₀, hz₀, hfz₀.le.trans hle⟩

/-- **Constant-Compact Value Continuity (Domain Version)**:
When the feasible set is a constant nonempty compact set `K` and `Function.uncurry f` is
continuous on `D ×ˢ K`, `parametricVal (fun _ ↦ K) f` is continuous on `D` (without requiring
`T2Space Y` or `IsClosed K`). -/
theorem continuousOn_parametricVal_const_compact {D : Set X} {K : Set Y} {f : X → Y → ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hf : ContinuousOn (Function.uncurry f) (D ×ˢ K)) :
    ContinuousOn (parametricVal (fun _ : X ↦ K) f) D := by
  intro xBar hxBar
  have hfK : ContinuousOn (f xBar) K :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hxBar, hy⟩
  have hSne : (parametricSolSet (fun _ : X ↦ K) f xBar).Nonempty :=
    nonempty_parametricSolSet_of_isCompact hK hKne hfK
  have hScomp : IsCompact (parametricSolSet (fun _ : X ↦ K) f xBar) :=
    isCompact_parametricSolSet_of_isCompact hK hfK
  have hbdd : ∀ᶠ x in 𝓝[D] xBar, BddBelow (f x '' K) := by
    filter_upwards [self_mem_nhdsWithin] with x hxD
    have hfx : ContinuousOn (f x) K :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hxD, hy⟩
    exact hfx.lowerSemicontinuousOn.bddBelow_of_isCompact hK
  have husc : UpperSemicontinuousWithinAt (parametricVal (fun _ : X ↦ K) f) D xBar :=
    upperSemicontinuousWithinAt_parametricVal hxBar
      (Filter.Eventually.of_forall fun _ ↦ Subset.rfl) hf hScomp hbdd
      (hasOptSetLscWithinAt_const hSne)
  have hlsc : LowerSemicontinuousWithinAt (parametricVal (fun _ : X ↦ K) f) D xBar := by
    rw [lowerSemicontinuousWithinAt_iff]
    intro β hβ
    have hβγ : β < (β + parametricVal (fun _ : X ↦ K) f xBar) / 2 := left_lt_add_div_two.mpr hβ
    have hγval : (β + parametricVal (fun _ : X ↦ K) f xBar) / 2 <
        parametricVal (fun _ : X ↦ K) f xBar := add_div_two_lt_right.mpr hβ
    have hbddBar : BddBelow (f xBar '' K) :=
      hfK.lowerSemicontinuousOn.bddBelow_of_isCompact hK
    have hcov : ∀ y : K,
        ∃ W : Set Y, IsOpen W ∧ (y : Y) ∈ W ∧
          ∃ U : Set X, IsOpen U ∧ xBar ∈ U ∧
            ∀ x ∈ U ∩ D, ∀ z ∈ W ∩ K, (β + parametricVal (fun _ : X ↦ K) f xBar) / 2 < f x z := by
      intro y
      have hfy : (β + parametricVal (fun _ : X ↦ K) f xBar) / 2 < f xBar y :=
        hγval.trans_le (parametricVal_le_of_mem hbddBar y.2)
      rcases exists_open_box_of_continuousOn hf hxBar y.2 isOpen_Ioi hfy with
        ⟨U, hUopen, hxU, W, hWopen, hyW, hbox⟩
      exact ⟨W, hWopen, hyW, U, hUopen, hxU, hbox⟩
    rcases exists_finset_cover_of_pointwise hK hcov with ⟨W, t, hWprop, htcover⟩
    choose U hUopen hxU hbox using fun y ↦ (hWprop y).2
    let Ux : Set X := ⋂ y ∈ t, U y
    have hUxnhds : Ux ∈ 𝓝 xBar :=
      (isOpen_biInter_finset fun y _ ↦ hUopen y).mem_nhds (mem_iInter₂.mpr fun y _ ↦ hxU y)
    filter_upwards [nhdsWithin_le_nhds hUxnhds, self_mem_nhdsWithin] with x hxUx hxD
    refine hβγ.trans_le (le_parametricVal_of_forall_le hKne fun z hz ↦ ?_)
    rcases mem_iUnion₂.mp (htcover hz) with ⟨y, hyt, hzW⟩
    exact (hbox y x ⟨mem_iInter₂.mp hxUx y hyt, hxD⟩ z ⟨hzW, hz⟩).le
  exact continuousWithinAt_iff_lower_upperSemicontinuousWithinAt.mpr ⟨hlsc, husc⟩

/-- **Constant-Compact Value Continuity (Global Version)**:
When `K` is nonempty and compact and `Function.uncurry f` is continuous on `univ ×ˢ K`,
`parametricVal (fun _ ↦ K) f` is continuous on `X`. -/
theorem continuous_parametricVal_const_compact {K : Set Y} {f : X → Y → ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hf : ContinuousOn (Function.uncurry f) (univ ×ˢ K)) :
    Continuous (parametricVal (fun _ : X ↦ K) f) :=
  continuousOn_univ.mp (continuousOn_parametricVal_const_compact hK hKne hf)

/-- **Constant-Compact Solution Upper Hemicontinuity (Domain Version)**:
When the feasible set is a constant nonempty compact set `K` and `Function.uncurry f` is
continuous on `D ×ˢ K`, the optimal solution multifunction `parametricSolSet (fun _ ↦ K) f` is
upper hemicontinuous on `D` (without requiring `T2Space Y` or `IsClosed K`). -/
theorem upperHemicontinuousOn_parametricSolSet_const_compact {D : Set X} {K : Set Y}
    {f : X → Y → ℝ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hf : ContinuousOn (Function.uncurry f) (D ×ˢ K)) :
    UpperHemicontinuousOn (parametricSolSet (fun _ : X ↦ K) f) D := by
  have hcontVal := continuousOn_parametricVal_const_compact hK hKne hf
  rw [upperHemicontinuousOn_iff_forall_isOpen]
  intro xBar hxBar U hUopen hSsub
  have hfK : ContinuousOn (f xBar) K :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hxBar, hy⟩
  have hbddBar : BddBelow (f xBar '' K) := hfK.lowerSemicontinuousOn.bddBelow_of_isCompact hK
  have hKU : IsCompact (K \ U) := hK.diff hUopen
  have hcov : ∀ y : (K \ U : Set Y),
      ∃ W : Set Y, IsOpen W ∧ (y : Y) ∈ W ∧
        ∃ V : Set X, V ∈ 𝓝[D] xBar ∧
          ∀ x ∈ V, ∀ z ∈ W ∩ K, z ∉ parametricSolSet (fun _ : X ↦ K) f x := by
    intro y
    rcases y.2 with ⟨hyK, hyNotU⟩
    have hyNotS : (y : Y) ∉ parametricSolSet (fun _ : X ↦ K) f xBar :=
      fun hyS ↦ hyNotU (hSsub hyS)
    have hne : f xBar y ≠ parametricVal (fun _ : X ↦ K) f xBar := fun heq ↦
      hyNotS ((mem_parametricSolSet_iff_eq_parametricVal hbddBar).mpr ⟨hyK, heq⟩)
    have hgt : parametricVal (fun _ : X ↦ K) f xBar < f xBar y :=
      lt_of_le_of_ne (parametricVal_le_of_mem hbddBar hyK) hne.symm
    have hval_lt_m :
        parametricVal (fun _ : X ↦ K) f xBar <
          (parametricVal (fun _ : X ↦ K) f xBar + f xBar y) / 2 :=
      left_lt_add_div_two.mpr hgt
    have hm_lt_fy : (parametricVal (fun _ : X ↦ K) f xBar + f xBar y) / 2 < f xBar y :=
      add_div_two_lt_right.mpr hgt
    rcases exists_open_box_of_continuousOn hf hxBar hyK isOpen_Ioi hm_lt_fy with
      ⟨Ux, hUxopen, hxUx, W, hWopen, hyW, hbox⟩
    have hval_ev : ∀ᶠ x in 𝓝[D] xBar,
        parametricVal (fun _ : X ↦ K) f x <
          (parametricVal (fun _ : X ↦ K) f xBar + f xBar y) / 2 :=
      (hcontVal xBar hxBar).upperSemicontinuousWithinAt _ hval_lt_m
    have hV :
        {x | x ∈ Ux ∧ x ∈ D ∧
          parametricVal (fun _ : X ↦ K) f x <
            (parametricVal (fun _ : X ↦ K) f xBar + f xBar y) / 2} ∈ 𝓝[D] xBar := by
      filter_upwards [nhdsWithin_le_nhds (hUxopen.mem_nhds hxUx),
        self_mem_nhdsWithin, hval_ev] with x hx1 hx2 hx3
      exact ⟨hx1, hx2, hx3⟩
    refine ⟨W, hWopen, hyW, _, hV, fun x ⟨hx1, hx2, hx3⟩ z ⟨hzW, hzK⟩ hzS ↦ ?_⟩
    have hfz : (parametricVal (fun _ : X ↦ K) f xBar + f xBar y) / 2 < f x z :=
      hbox x ⟨hx1, hx2⟩ z ⟨hzW, hzK⟩
    have heq : f x z = parametricVal (fun _ : X ↦ K) f x :=
      eq_parametricVal_of_mem_parametricSolSet hzS
    linarith
  rcases exists_finset_cover_of_pointwise hKU hcov with ⟨W, t, hWprop, htcover⟩
  choose V hVnhds hnotS using fun y ↦ (hWprop y).2
  have hVinter : (⋂ y ∈ t, V y) ∈ 𝓝[D] xBar := (biInter_finset_mem t).mpr fun y _ ↦ hVnhds y
  filter_upwards [hVinter] with x hxV z hzS
  have hzK : z ∈ K := hzS.1
  by_contra hzNotU
  rcases mem_iUnion₂.mp (htcover ⟨hzK, hzNotU⟩) with ⟨y, hyt, hzW⟩
  exact hnotS y x (mem_iInter₂.mp hxV y hyt) z ⟨hzW, hzK⟩ hzS

/-- **Constant-Compact Solution Upper Hemicontinuity (Global Version)**:
When `K` is nonempty and compact and `Function.uncurry f` is continuous on `univ ×ˢ K`,
`parametricSolSet (fun _ ↦ K) f` is upper hemicontinuous on `X`. -/
theorem upperHemicontinuous_parametricSolSet_const_compact {K : Set Y} {f : X → Y → ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hf : ContinuousOn (Function.uncurry f) (univ ×ˢ K)) :
    UpperHemicontinuous (parametricSolSet (fun _ : X ↦ K) f) :=
  upperHemicontinuousOn_univ_iff.mp
    (upperHemicontinuousOn_parametricSolSet_const_compact hK hKne hf)

/-- Singleton selection continuity: if a correspondence `S` is upper hemicontinuous within `D`
at `xBar` with singleton value `S xBar = {yBar}`, then every eventually feasible selector
`ySel x ∈ S x` converges to `yBar` along `𝓝[D] xBar`. -/
theorem tendsto_of_upperHemicontinuousWithinAt_singleton {S : X → Set Y} {D : Set X}
    {xBar : X} {yBar : Y} {ySel : X → Y}
    (huhc : UpperHemicontinuousWithinAt S D xBar)
    (hsingle : S xBar = {yBar})
    (hsel : ∀ᶠ x in 𝓝[D] xBar, ySel x ∈ S x) :
    Tendsto ySel (𝓝[D] xBar) (𝓝 yBar) := by
  rw [tendsto_nhds]
  intro U hUopen hyU
  have hSsub : S xBar ⊆ U := by rw [hsingle]; exact singleton_subset_iff.mpr hyU
  filter_upwards [huhc.forall_isOpen U hUopen hSsub, hsel] with x hxsub hxsel
  exact hxsub hxsel

/-- Metric thickening bridge: an upper hemicontinuous correspondence `S` within `D` at `xBar`
into a `PseudoMetricSpace Y'` eventually maps into `Metric.thickening ε (S xBar)` for every
`0 < ε`. -/
theorem eventually_subset_thickening_of_upperHemicontinuousWithinAt {Y' : Type*}
    [PseudoMetricSpace Y'] {S : X → Set Y'} {D : Set X} {xBar : X}
    (huhc : UpperHemicontinuousWithinAt S D xBar) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[D] xBar, S x ⊆ Metric.thickening ε (S xBar) :=
  huhc.forall_isOpen (Metric.thickening ε (S xBar)) Metric.isOpen_thickening
    (Metric.self_subset_thickening hε (S xBar))

end ConstantCompactAndBridges

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: for `f x y = (x - y) ^ 2` on the compact feasible interval `[-1, 1]`,
`parametricVal` is continuous on `ℝ`, `parametricSolSet` is upper hemicontinuous on `ℝ`, and at
`x = 0` the optimal value is `0` with unique minimizer `0`. -/
theorem parametricInfimum_quadratic_Icc_witness :
    let K : Set ℝ := Icc (-1 : ℝ) 1
    let Φ : ℝ → Set ℝ := fun _ ↦ K
    let f : ℝ → ℝ → ℝ := fun x y ↦ (x - y) ^ 2
    Continuous (parametricVal Φ f) ∧
      UpperHemicontinuous (parametricSolSet Φ f) ∧
      parametricVal Φ f 0 = 0 ∧
      parametricSolSet Φ f 0 = {0} := by
  intro K Φ f
  have hK : IsCompact K := isCompact_Icc
  have hKne : K.Nonempty := ⟨0, by norm_num [K]⟩
  have hf : Continuous (Function.uncurry f) :=
    ((continuous_fst.sub continuous_snd).pow 2)
  have hcont : Continuous (parametricVal Φ f) :=
    continuous_parametricVal_const_compact hK hKne hf.continuousOn
  have huhc : UpperHemicontinuous (parametricSolSet Φ f) :=
    upperHemicontinuous_parametricSolSet_const_compact hK hKne hf.continuousOn
  have h0mem : (0 : ℝ) ∈ K := by norm_num [K]
  have h0min : IsMinOn (f 0) K 0 := by
    intro y _
    change (0 - 0 : ℝ) ^ 2 ≤ (0 - y) ^ 2
    nlinarith
  have h0sol : (0 : ℝ) ∈ parametricSolSet Φ f 0 := ⟨h0mem, h0min⟩
  have hval0 : parametricVal Φ f 0 = 0 := by
    have heq := eq_parametricVal_of_mem_parametricSolSet h0sol
    simpa [f] using heq.symm
  have hsol0 : parametricSolSet Φ f 0 = {0} := by
    ext y
    simp only [mem_parametricSolSet_iff, mem_singleton_iff]
    refine ⟨fun ⟨_, hymin⟩ ↦ ?_, fun hy ↦ hy ▸ h0sol⟩
    have hle : (0 - y) ^ 2 ≤ (0 - 0 : ℝ) ^ 2 := hymin h0mem
    nlinarith
  exact ⟨hcont, huhc, hval0, hsol0⟩

/-- Sharpness counterexample: for `Φ x = univ : Set ℝ` and `f x y = (x * y - 1) ^ 2`, `f` is
jointly continuous and `Φ` is closed and constant, yet inf-compactness fails at `xBar = 0` and
`parametricVal Φ f` is discontinuous at `0` (`parametricVal Φ f 0 = 1`, while
`parametricVal Φ f x = 0` for every `x ≠ 0`). -/
theorem parametricInfimum_hyperbola_counterexample :
    let Φ : ℝ → Set ℝ := fun _ ↦ univ
    let f : ℝ → ℝ → ℝ := fun x y ↦ (x * y - 1) ^ 2
    Continuous (Function.uncurry f) ∧
      IsClosedMultifunction Φ ∧
      parametricVal Φ f 0 = 1 ∧
      (∀ x : ℝ, x ≠ 0 → parametricVal Φ f x = 0) ∧
      ¬ ContinuousAt (parametricVal Φ f) 0 ∧
      ¬ HasInfCompactnessAt Φ f 0 := by
  intro Φ f
  have hf : Continuous (Function.uncurry f) :=
    ((continuous_fst.mul continuous_snd).sub continuous_const).pow 2
  have hΦ : IsClosedMultifunction Φ := isClosedMultifunction_const isClosed_univ
  have hval0 : parametricVal Φ f 0 = 1 := by
    have h0sol : (0 : ℝ) ∈ parametricSolSet Φ f 0 := by
      refine ⟨mem_univ 0, fun y _ ↦ ?_⟩
      simp [f]
    have heq := eq_parametricVal_of_mem_parametricSolSet h0sol
    simpa [f] using heq.symm
  have hval_ne : ∀ x : ℝ, x ≠ 0 → parametricVal Φ f x = 0 := by
    intro x hx
    have hsol : x⁻¹ ∈ parametricSolSet Φ f x := by
      refine ⟨mem_univ x⁻¹, fun y _ ↦ ?_⟩
      change (x * x⁻¹ - 1) ^ 2 ≤ (x * y - 1) ^ 2
      rw [mul_inv_cancel₀ hx]
      nlinarith
    have heq := eq_parametricVal_of_mem_parametricSolSet hsol
    rw [← heq]
    change (x * x⁻¹ - 1) ^ 2 = 0
    rw [mul_inv_cancel₀ hx]
    norm_num
  have hnotcont : ¬ ContinuousAt (parametricVal Φ f) 0 := by
    intro hcont
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ), parametricVal Φ f x ∈ Ioi (1 / 2 : ℝ) := by
      have hmem : Ioi (1 / 2 : ℝ) ∈ 𝓝 (parametricVal Φ f 0) :=
        isOpen_Ioi.mem_nhds (by rw [hval0]; norm_num)
      exact hcont hmem
    rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδpos, hδ⟩
    have hpt : (δ / 2 : ℝ) ≠ 0 := by linarith
    have hdist : dist (δ / 2 : ℝ) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    have hlt : (1 / 2 : ℝ) < parametricVal Φ f (δ / 2) := hδ hdist
    rw [hval_ne (δ / 2) hpt] at hlt
    linarith
  have hnotinf : ¬ HasInfCompactnessAt Φ f 0 := by
    intro hinf
    have h0sol : (0 : ℝ) ∈ parametricSolSet Φ f 0 :=
      ⟨mem_univ 0, fun y _ ↦ by simp [f]⟩
    have hlsc : HasOptSetLscAt Φ f 0 := hasOptSetLscWithinAt_const ⟨0, h0sol⟩
    exact hnotcont (continuousAt_parametricVal hf hΦ hinf hlsc)
  exact ⟨hf, hΦ, hval0, hval_ne, hnotcont, hnotinf⟩

end Witnesses

end Optimization

end
