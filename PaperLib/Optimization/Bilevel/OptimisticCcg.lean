module

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Data.Matrix.Mul

import PaperLib.Optimization.Benders.Basic
import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimistic Bilevel Reduction, Mixed-LP KKT Conditions, and Column-and-Constraint Generation

Reusable optimization infrastructure for scenario-indexed sequential two-subproblem
optimistic bilevel programs, single-parameter evaluation (`SP1` + `SP2`), mixed
equality-inequality linear program Karush–Kuhn–Tucker (KKT) characterizations, Big-$M$
complementarity linearizations, high-point master relaxations for column-and-constraint
generation (C&CG), and $\varepsilon$-optimality termination certificates:

1. **Sequential two-subproblem optimistic bilevel reduction**: equivalence between two-level
   optimistic bilevel optimality (where the lower-level second stage minimizes `f₂ s`) and the
   reduced single-level-second-stage problem (under `[Nonempty S]` and second-stage attainment),
   together with an explicit bridge predicate.
2. **Optimistic single-parameter evaluation (`SP1` + `SP2`)**: exact equivalence between `SP2`
   optimality under the `f₁ v ≤ c₁` cut (where `c₁` is the `SP1` minimum) and both reduced and
   two-level single-scenario optimistic bilevel evaluation.
3. **Mixed equality-inequality LP KKT & Big-$M$ complementarity**: `IsMixedLPFeasible`,
   `IsMixedLPOpt`, `IsMixedLPKKT`, and exact KKT necessity/sufficiency via stacked inequality
   reduction to `Optimization.isQPPrimalOpt_iff_exists_isQPKKT` with zero Hessian, plus exact
   Big-$M$ complementarity equivalence `IsComplementarityBigM`.
4. **High-point master problem & C&CG bounding**: `IsCcgMasterFeasible`, `ccgMasterObj`,
   `IsCcgMasterOpt`, valid lower-bound extension
   `ccgMaster_valid_lowerBound_of_enumerated_feasible`, lower-bound inequalities,
   complete-enumeration exactness, and `ccg_eps_optimal_of_gap_le` via
   `PaperLib.Optimization.eps_optimal_of_relativeOptimalityGap_le`.
5. **Witnesses & sharpness counterexamples**: nontrivial `Fin 2` positive witness and three
   sharpness counterexamples (negative second-stage upper-level weight, insufficient Big-$M$, and
   continuous-infeasible enumerated binary decision).

## Main declarations

- `Optimization.Bilevel.twoLevelBilevelObj`,
  `Optimization.Bilevel.IsTwoLevelBilevelFeasible`,
  `Optimization.Bilevel.IsReducedBilevelFeasible`,
  `Optimization.Bilevel.IsBridgeBilevelFeasible`,
  `Optimization.Bilevel.IsTwoLevelBilevelOpt`, `Optimization.Bilevel.IsReducedBilevelOpt`,
  `Optimization.Bilevel.IsBridgeBilevelOpt`,
  `Optimization.Bilevel.isBridgeBilevelFeasible_iff_isTwoLevelBilevelFeasible`,
  `Optimization.Bilevel.isBridgeBilevelOpt_iff_isTwoLevelBilevelOpt`,
  `Optimization.Bilevel.isMinOn_secondStage_of_isReducedBilevelOpt`,
  `Optimization.Bilevel.IsReducedBilevelOpt.isTwoLevelBilevelOpt`,
  `Optimization.Bilevel.isTwoLevelBilevelOpt_iff_isReducedBilevelOpt`.
- `Optimization.Bilevel.IsSP1Opt`, `Optimization.Bilevel.IsSP2Feasible`,
  `Optimization.Bilevel.IsSP2Opt`, `Optimization.Bilevel.isSP2Feasible_iff_isMinOn_first`,
  `Optimization.Bilevel.isSP2Opt_iff_optimistic_eval`,
  `Optimization.Bilevel.isSP2Opt_iff_twoLevel_eval`,
  `Optimization.Bilevel.isSP2Opt_iff_isTwoLevelBilevelOpt_unit`.
- `Optimization.Bilevel.IsMixedLPFeasible`, `Optimization.Bilevel.IsMixedLPOpt`,
  `Optimization.Bilevel.IsMixedLPKKT`, `Optimization.Bilevel.isMixedLPOpt_iff_exists_isMixedLPKKT`,
  `Optimization.Bilevel.IsComplementarityBigM`,
  `Optimization.Bilevel.IsComplementarityBigM.mul_eq_zero`,
  `Optimization.Bilevel.exists_isComplementarityBigM_iff`.
- `Optimization.Bilevel.IsCcgMasterFeasible`, `Optimization.Bilevel.ccgMasterObj`,
  `Optimization.Bilevel.IsCcgMasterOpt`,
  `Optimization.Bilevel.ccgMaster_valid_lowerBound_of_enumerated_feasible`,
  `Optimization.Bilevel.IsCcgMasterOpt.le_of_isReducedBilevelFeasible`,
  `Optimization.Bilevel.IsCcgMasterOpt.le_of_isTwoLevelBilevelFeasible`,
  `Optimization.Bilevel.isReducedBilevelFeasible_of_isCcgMasterFeasible_complete`,
  `Optimization.Bilevel.ccg_eps_optimal_of_gap_le`.
- `Optimization.Bilevel.exists_optimisticCcg_positive_witness_fin2`,
  `Optimization.Bilevel.exists_neg_secondStage_counterexample_fin2`,
  `Optimization.Bilevel.exists_insufficient_bigM_counterexample`,
  `Optimization.Bilevel.exists_infeasible_enum_ccgMaster_counterexample`.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Optimization.Bilevel

/-! ### Part 1: Scenario-Indexed Sequential Two-Subproblem Optimistic Bilevel Reduction -/

section TwoLevelBilevel

variable {S U V W : Type*}

section Obj
variable [Fintype S]

/-- Scenario-averaged optimistic bilevel objective
`(|S|⁻¹) * ∑ s, (g₁ s (v s) + f₂ s (z s))`. -/
noncomputable def twoLevelBilevelObj (g₁ : S → V → ℝ) (f₂ : S → W → ℝ)
    (v : S → V) (z : S → W) : ℝ :=
  ((Fintype.card S : ℝ)⁻¹) * ∑ s : S, (g₁ s (v s) + f₂ s (z s))

lemma twoLevelBilevelObj_def (g₁ : S → V → ℝ) (f₂ : S → W → ℝ) (v : S → V) (z : S → W) :
    twoLevelBilevelObj g₁ f₂ v z =
      ((Fintype.card S : ℝ)⁻¹) * ∑ s : S, (g₁ s (v s) + f₂ s (z s)) := rfl

@[simp, grind =]
lemma twoLevelBilevelObj_apply (g₁ : S → V → ℝ) (f₂ : S → W → ℝ) (v : S → V) (z : S → W) :
    twoLevelBilevelObj g₁ f₂ v z =
      ((Fintype.card S : ℝ)⁻¹) * ∑ s : S, (g₁ s (v s) + f₂ s (z s)) := rfl

end Obj

section FeasDefs
variable (P : Set U) (X : S → U → Set V) (Z : S → U → V → Set W)
  (f₁ : S → V → ℝ) (f₂ : S → W → ℝ)

/-- Two-level optimistic bilevel feasibility: `w ∈ P`, each `v s` minimizes `f₁ s` on `X s w`,
and each `z s` minimizes `f₂ s` on `Z s w (v s)`. -/
def IsTwoLevelBilevelFeasible (w : U) (v : S → V) (z : S → W) : Prop :=
  w ∈ P ∧
    (∀ s, v s ∈ X s w ∧ IsMinOn (f₁ s) (X s w) (v s)) ∧
    (∀ s, z s ∈ Z s w (v s) ∧ IsMinOn (f₂ s) (Z s w (v s)) (z s))

lemma isTwoLevelBilevelFeasible_def (w : U) (v : S → V) (z : S → W) :
    IsTwoLevelBilevelFeasible P X Z f₁ f₂ w v z =
      (w ∈ P ∧
        (∀ s, v s ∈ X s w ∧ IsMinOn (f₁ s) (X s w) (v s)) ∧
        (∀ s, z s ∈ Z s w (v s) ∧ IsMinOn (f₂ s) (Z s w (v s)) (z s))) := rfl

/-- Reduced optimistic bilevel feasibility: `w ∈ P`, each `v s` minimizes `f₁ s` on `X s w`,
and each `z s` satisfies `z s ∈ Z s w (v s)` without explicitly requiring second-stage
optimality. -/
def IsReducedBilevelFeasible (w : U) (v : S → V) (z : S → W) : Prop :=
  w ∈ P ∧
    (∀ s, v s ∈ X s w ∧ IsMinOn (f₁ s) (X s w) (v s)) ∧
    (∀ s, z s ∈ Z s w (v s))

lemma isReducedBilevelFeasible_def (w : U) (v : S → V) (z : S → W) :
    IsReducedBilevelFeasible P X Z f₁ w v z =
      (w ∈ P ∧
        (∀ s, v s ∈ X s w ∧ IsMinOn (f₁ s) (X s w) (v s)) ∧
        (∀ s, z s ∈ Z s w (v s))) := rfl

/-- Bridge optimistic bilevel feasibility carrying both explicit second-stage membership
`∀ s, z s ∈ Z s w (v s)` and second-stage optimality. -/
def IsBridgeBilevelFeasible (w : U) (v : S → V) (z : S → W) : Prop :=
  w ∈ P ∧
    (∀ s, v s ∈ X s w ∧ IsMinOn (f₁ s) (X s w) (v s)) ∧
    (∀ s, z s ∈ Z s w (v s)) ∧
    (∀ s, z s ∈ Z s w (v s) ∧ IsMinOn (f₂ s) (Z s w (v s)) (z s))

lemma isBridgeBilevelFeasible_def (w : U) (v : S → V) (z : S → W) :
    IsBridgeBilevelFeasible P X Z f₁ f₂ w v z =
      (w ∈ P ∧
        (∀ s, v s ∈ X s w ∧ IsMinOn (f₁ s) (X s w) (v s)) ∧
        (∀ s, z s ∈ Z s w (v s)) ∧
        (∀ s, z s ∈ Z s w (v s) ∧ IsMinOn (f₂ s) (Z s w (v s)) (z s))) := rfl

end FeasDefs

section FeasAPI
variable {P : Set U} {X : S → U → Set V} {Z : S → U → V → Set W}
  {f₁ : S → V → ℝ} {f₂ : S → W → ℝ} {w : U} {v : S → V} {z : S → W}

@[simp, grind =]
lemma isTwoLevelBilevelFeasible_iff :
    IsTwoLevelBilevelFeasible P X Z f₁ f₂ w v z ↔
      w ∈ P ∧
        (∀ s, v s ∈ X s w ∧ IsMinOn (f₁ s) (X s w) (v s)) ∧
        (∀ s, z s ∈ Z s w (v s) ∧ IsMinOn (f₂ s) (Z s w (v s)) (z s)) := Iff.rfl

/-- Upper-level feasibility projection from `IsTwoLevelBilevelFeasible`. -/
theorem IsTwoLevelBilevelFeasible.mem_upper
    (h : IsTwoLevelBilevelFeasible P X Z f₁ f₂ w v z) : w ∈ P := h.1

/-- First-stage lower-level membership projection from `IsTwoLevelBilevelFeasible`. -/
theorem IsTwoLevelBilevelFeasible.mem_firstStage
    (h : IsTwoLevelBilevelFeasible P X Z f₁ f₂ w v z) (s : S) : v s ∈ X s w := (h.2.1 s).1

/-- First-stage lower-level optimality projection from `IsTwoLevelBilevelFeasible`. -/
theorem IsTwoLevelBilevelFeasible.isMinOn_firstStage
    (h : IsTwoLevelBilevelFeasible P X Z f₁ f₂ w v z) (s : S) :
    IsMinOn (f₁ s) (X s w) (v s) := (h.2.1 s).2

/-- Second-stage lower-level membership projection from `IsTwoLevelBilevelFeasible`. -/
theorem IsTwoLevelBilevelFeasible.mem_secondStage
    (h : IsTwoLevelBilevelFeasible P X Z f₁ f₂ w v z) (s : S) : z s ∈ Z s w (v s) := (h.2.2 s).1

/-- Second-stage lower-level optimality projection from `IsTwoLevelBilevelFeasible`. -/
theorem IsTwoLevelBilevelFeasible.isMinOn_secondStage
    (h : IsTwoLevelBilevelFeasible P X Z f₁ f₂ w v z) (s : S) :
    IsMinOn (f₂ s) (Z s w (v s)) (z s) := (h.2.2 s).2

/-- Every two-level bilevel feasible point is reduced-bilevel feasible. -/
theorem IsTwoLevelBilevelFeasible.toReduced
    (h : IsTwoLevelBilevelFeasible P X Z f₁ f₂ w v z) :
    IsReducedBilevelFeasible P X Z f₁ w v z :=
  ⟨h.1, h.2.1, fun s ↦ (h.2.2 s).1⟩

@[simp, grind =]
lemma isReducedBilevelFeasible_iff :
    IsReducedBilevelFeasible P X Z f₁ w v z ↔
      w ∈ P ∧
        (∀ s, v s ∈ X s w ∧ IsMinOn (f₁ s) (X s w) (v s)) ∧
        (∀ s, z s ∈ Z s w (v s)) := Iff.rfl

/-- Upper-level feasibility projection from `IsReducedBilevelFeasible`. -/
theorem IsReducedBilevelFeasible.mem_upper
    (h : IsReducedBilevelFeasible P X Z f₁ w v z) : w ∈ P := h.1

/-- First-stage lower-level membership projection from `IsReducedBilevelFeasible`. -/
theorem IsReducedBilevelFeasible.mem_firstStage
    (h : IsReducedBilevelFeasible P X Z f₁ w v z) (s : S) : v s ∈ X s w := (h.2.1 s).1

/-- First-stage lower-level optimality projection from `IsReducedBilevelFeasible`. -/
theorem IsReducedBilevelFeasible.isMinOn_firstStage
    (h : IsReducedBilevelFeasible P X Z f₁ w v z) (s : S) :
    IsMinOn (f₁ s) (X s w) (v s) := (h.2.1 s).2

/-- Second-stage lower-level membership projection from `IsReducedBilevelFeasible`. -/
theorem IsReducedBilevelFeasible.mem_secondStage
    (h : IsReducedBilevelFeasible P X Z f₁ w v z) (s : S) : z s ∈ Z s w (v s) := h.2.2 s

@[simp, grind =]
lemma isBridgeBilevelFeasible_iff :
    IsBridgeBilevelFeasible P X Z f₁ f₂ w v z ↔
      w ∈ P ∧
        (∀ s, v s ∈ X s w ∧ IsMinOn (f₁ s) (X s w) (v s)) ∧
        (∀ s, z s ∈ Z s w (v s)) ∧
        (∀ s, z s ∈ Z s w (v s) ∧ IsMinOn (f₂ s) (Z s w (v s)) (z s)) := Iff.rfl

/-- Upper-level feasibility projection from `IsBridgeBilevelFeasible`. -/
theorem IsBridgeBilevelFeasible.mem_upper
    (h : IsBridgeBilevelFeasible P X Z f₁ f₂ w v z) : w ∈ P := h.1

/-- First-stage lower-level membership projection from `IsBridgeBilevelFeasible`. -/
theorem IsBridgeBilevelFeasible.mem_firstStage
    (h : IsBridgeBilevelFeasible P X Z f₁ f₂ w v z) (s : S) : v s ∈ X s w := (h.2.1 s).1

/-- First-stage lower-level optimality projection from `IsBridgeBilevelFeasible`. -/
theorem IsBridgeBilevelFeasible.isMinOn_firstStage
    (h : IsBridgeBilevelFeasible P X Z f₁ f₂ w v z) (s : S) :
    IsMinOn (f₁ s) (X s w) (v s) := (h.2.1 s).2

/-- Second-stage lower-level membership projection from `IsBridgeBilevelFeasible`. -/
theorem IsBridgeBilevelFeasible.mem_secondStage
    (h : IsBridgeBilevelFeasible P X Z f₁ f₂ w v z) (s : S) : z s ∈ Z s w (v s) := h.2.2.1 s

/-- Second-stage lower-level optimality projection from `IsBridgeBilevelFeasible`. -/
theorem IsBridgeBilevelFeasible.isMinOn_secondStage
    (h : IsBridgeBilevelFeasible P X Z f₁ f₂ w v z) (s : S) :
    IsMinOn (f₂ s) (Z s w (v s)) (z s) := (h.2.2.2 s).2

/-- Exact equivalence between bridge and two-level optimistic bilevel feasibility. -/
theorem isBridgeBilevelFeasible_iff_isTwoLevelBilevelFeasible :
    IsBridgeBilevelFeasible P X Z f₁ f₂ w v z ↔
      IsTwoLevelBilevelFeasible P X Z f₁ f₂ w v z :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.2⟩, fun h ↦ ⟨h.1, h.2.1, fun s ↦ (h.2.2 s).1, h.2.2⟩⟩

end FeasAPI

section OptDefs
variable [Fintype S] (P : Set U) (X : S → U → Set V) (Z : S → U → V → Set W)
  (f₁ : S → V → ℝ) (g₁ : S → V → ℝ) (f₂ : S → W → ℝ)

/-- Global optimality for the two-level optimistic bilevel problem wrt `twoLevelBilevelObj`. -/
def IsTwoLevelBilevelOpt (w : U) (v : S → V) (z : S → W) : Prop :=
  IsTwoLevelBilevelFeasible P X Z f₁ f₂ w v z ∧
    ∀ w' v' z', IsTwoLevelBilevelFeasible P X Z f₁ f₂ w' v' z' →
      twoLevelBilevelObj g₁ f₂ v z ≤ twoLevelBilevelObj g₁ f₂ v' z'

lemma isTwoLevelBilevelOpt_def (w : U) (v : S → V) (z : S → W) :
    IsTwoLevelBilevelOpt P X Z f₁ g₁ f₂ w v z =
      (IsTwoLevelBilevelFeasible P X Z f₁ f₂ w v z ∧
        ∀ w' v' z', IsTwoLevelBilevelFeasible P X Z f₁ f₂ w' v' z' →
          twoLevelBilevelObj g₁ f₂ v z ≤ twoLevelBilevelObj g₁ f₂ v' z') := rfl

/-- Global optimality for the reduced optimistic bilevel problem wrt `twoLevelBilevelObj`. -/
def IsReducedBilevelOpt (w : U) (v : S → V) (z : S → W) : Prop :=
  IsReducedBilevelFeasible P X Z f₁ w v z ∧
    ∀ w' v' z', IsReducedBilevelFeasible P X Z f₁ w' v' z' →
      twoLevelBilevelObj g₁ f₂ v z ≤ twoLevelBilevelObj g₁ f₂ v' z'

lemma isReducedBilevelOpt_def (w : U) (v : S → V) (z : S → W) :
    IsReducedBilevelOpt P X Z f₁ g₁ f₂ w v z =
      (IsReducedBilevelFeasible P X Z f₁ w v z ∧
        ∀ w' v' z', IsReducedBilevelFeasible P X Z f₁ w' v' z' →
          twoLevelBilevelObj g₁ f₂ v z ≤ twoLevelBilevelObj g₁ f₂ v' z') := rfl

/-- Global optimality for the bridge optimistic bilevel problem wrt `twoLevelBilevelObj`. -/
def IsBridgeBilevelOpt (w : U) (v : S → V) (z : S → W) : Prop :=
  IsBridgeBilevelFeasible P X Z f₁ f₂ w v z ∧
    ∀ w' v' z', IsBridgeBilevelFeasible P X Z f₁ f₂ w' v' z' →
      twoLevelBilevelObj g₁ f₂ v z ≤ twoLevelBilevelObj g₁ f₂ v' z'

lemma isBridgeBilevelOpt_def (w : U) (v : S → V) (z : S → W) :
    IsBridgeBilevelOpt P X Z f₁ g₁ f₂ w v z =
      (IsBridgeBilevelFeasible P X Z f₁ f₂ w v z ∧
        ∀ w' v' z', IsBridgeBilevelFeasible P X Z f₁ f₂ w' v' z' →
          twoLevelBilevelObj g₁ f₂ v z ≤ twoLevelBilevelObj g₁ f₂ v' z') := rfl

end OptDefs

section OptAPI
variable [Fintype S] {P : Set U} {X : S → U → Set V} {Z : S → U → V → Set W}
  {f₁ : S → V → ℝ} {g₁ : S → V → ℝ} {f₂ : S → W → ℝ}
  {w w' : U} {v v' : S → V} {z z' : S → W}

@[simp, grind =]
lemma isTwoLevelBilevelOpt_iff :
    IsTwoLevelBilevelOpt P X Z f₁ g₁ f₂ w v z ↔
      IsTwoLevelBilevelFeasible P X Z f₁ f₂ w v z ∧
        ∀ w' v' z', IsTwoLevelBilevelFeasible P X Z f₁ f₂ w' v' z' →
          twoLevelBilevelObj g₁ f₂ v z ≤ twoLevelBilevelObj g₁ f₂ v' z' := Iff.rfl

/-- Feasibility projection from `IsTwoLevelBilevelOpt`. -/
theorem IsTwoLevelBilevelOpt.feasible
    (h : IsTwoLevelBilevelOpt P X Z f₁ g₁ f₂ w v z) :
    IsTwoLevelBilevelFeasible P X Z f₁ f₂ w v z := h.1

/-- Objective inequality projection from `IsTwoLevelBilevelOpt`. -/
theorem IsTwoLevelBilevelOpt.le_of_feasible
    (h : IsTwoLevelBilevelOpt P X Z f₁ g₁ f₂ w v z)
    (h' : IsTwoLevelBilevelFeasible P X Z f₁ f₂ w' v' z') :
    twoLevelBilevelObj g₁ f₂ v z ≤ twoLevelBilevelObj g₁ f₂ v' z' := h.2 w' v' z' h'

@[simp, grind =]
lemma isReducedBilevelOpt_iff :
    IsReducedBilevelOpt P X Z f₁ g₁ f₂ w v z ↔
      IsReducedBilevelFeasible P X Z f₁ w v z ∧
        ∀ w' v' z', IsReducedBilevelFeasible P X Z f₁ w' v' z' →
          twoLevelBilevelObj g₁ f₂ v z ≤ twoLevelBilevelObj g₁ f₂ v' z' := Iff.rfl

/-- Feasibility projection from `IsReducedBilevelOpt`. -/
theorem IsReducedBilevelOpt.feasible
    (h : IsReducedBilevelOpt P X Z f₁ g₁ f₂ w v z) :
    IsReducedBilevelFeasible P X Z f₁ w v z := h.1

/-- Objective inequality projection from `IsReducedBilevelOpt`. -/
theorem IsReducedBilevelOpt.le_of_feasible
    (h : IsReducedBilevelOpt P X Z f₁ g₁ f₂ w v z)
    (h' : IsReducedBilevelFeasible P X Z f₁ w' v' z') :
    twoLevelBilevelObj g₁ f₂ v z ≤ twoLevelBilevelObj g₁ f₂ v' z' := h.2 w' v' z' h'

@[simp, grind =]
lemma isBridgeBilevelOpt_iff :
    IsBridgeBilevelOpt P X Z f₁ g₁ f₂ w v z ↔
      IsBridgeBilevelFeasible P X Z f₁ f₂ w v z ∧
        ∀ w' v' z', IsBridgeBilevelFeasible P X Z f₁ f₂ w' v' z' →
          twoLevelBilevelObj g₁ f₂ v z ≤ twoLevelBilevelObj g₁ f₂ v' z' := Iff.rfl

/-- Feasibility projection from `IsBridgeBilevelOpt`. -/
theorem IsBridgeBilevelOpt.feasible
    (h : IsBridgeBilevelOpt P X Z f₁ g₁ f₂ w v z) :
    IsBridgeBilevelFeasible P X Z f₁ f₂ w v z := h.1

/-- Objective inequality projection from `IsBridgeBilevelOpt`. -/
theorem IsBridgeBilevelOpt.le_of_feasible
    (h : IsBridgeBilevelOpt P X Z f₁ g₁ f₂ w v z)
    (h' : IsBridgeBilevelFeasible P X Z f₁ f₂ w' v' z') :
    twoLevelBilevelObj g₁ f₂ v z ≤ twoLevelBilevelObj g₁ f₂ v' z' := h.2 w' v' z' h'

/-- Exact equivalence between bridge and two-level optimistic bilevel optimality. -/
theorem isBridgeBilevelOpt_iff_isTwoLevelBilevelOpt :
    IsBridgeBilevelOpt P X Z f₁ g₁ f₂ w v z ↔
      IsTwoLevelBilevelOpt P X Z f₁ g₁ f₂ w v z := by
  simp only [isBridgeBilevelOpt_iff, isTwoLevelBilevelOpt_iff,
    isBridgeBilevelFeasible_iff_isTwoLevelBilevelFeasible]

/-- On a nonempty finite scenario set `S`, any optimal solution of the reduced bilevel problem
automatically minimizes `f₂ s₀` over `Z s₀ w (v s₀)` for every scenario `s₀ : S`. -/
theorem isMinOn_secondStage_of_isReducedBilevelOpt [Nonempty S]
    (h : IsReducedBilevelOpt P X Z f₁ g₁ f₂ w v z) (s₀ : S) :
    IsMinOn (f₂ s₀) (Z s₀ w (v s₀)) (z s₀) := by
  classical
  intro z₀ hz₀
  let zCand : S → W := fun s ↦ if s = s₀ then z₀ else z s
  have hFeas : IsReducedBilevelFeasible P X Z f₁ w v zCand := by
    refine ⟨h.feasible.mem_upper, h.feasible.2.1, fun s ↦ ?_⟩
    dsimp [zCand]
    split_ifs with hs
    · subst hs; exact hz₀
    · exact h.feasible.mem_secondStage s
  have hObj : twoLevelBilevelObj g₁ f₂ v z ≤ twoLevelBilevelObj g₁ f₂ v zCand :=
    h.le_of_feasible hFeas
  have hPos : (0 : ℝ) < (Fintype.card S : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [twoLevelBilevelObj_apply, twoLevelBilevelObj_apply] at hObj
  have hSumLe : ∑ s : S, (g₁ s (v s) + f₂ s (z s)) ≤
      ∑ s : S, (g₁ s (v s) + f₂ s (zCand s)) :=
    le_of_mul_le_mul_left hObj hPos
  rw [← Finset.add_sum_erase Finset.univ (fun s ↦ g₁ s (v s) + f₂ s (z s)) (Finset.mem_univ s₀),
    ← Finset.add_sum_erase Finset.univ (fun s ↦ g₁ s (v s) + f₂ s (zCand s))
      (Finset.mem_univ s₀)] at hSumLe
  have hTail : ∑ s ∈ Finset.univ.erase s₀, (g₁ s (v s) + f₂ s (z s)) =
      ∑ s ∈ Finset.univ.erase s₀, (g₁ s (v s) + f₂ s (zCand s)) :=
    Finset.sum_congr rfl fun s hs ↦ by
      simp [zCand, (Finset.mem_erase.mp hs).1]
  rw [hTail] at hSumLe
  simp only [zCand, ↓reduceIte] at hSumLe
  change f₂ s₀ (z s₀) ≤ f₂ s₀ z₀
  linarith

/-- On a nonempty finite scenario set `S`, every optimal solution of the reduced optimistic bilevel
problem is optimal for the original two-subproblem bilevel problem. -/
theorem IsReducedBilevelOpt.isTwoLevelBilevelOpt [Nonempty S]
    (h : IsReducedBilevelOpt P X Z f₁ g₁ f₂ w v z) :
    IsTwoLevelBilevelOpt P X Z f₁ g₁ f₂ w v z :=
  ⟨⟨h.feasible.mem_upper, h.feasible.2.1,
      fun s ↦ ⟨h.feasible.mem_secondStage s, isMinOn_secondStage_of_isReducedBilevelOpt h s⟩⟩,
    fun _ _ _ h' ↦ h.le_of_feasible h'.toReduced⟩

/-- Complete equivalence between two-level and reduced optimistic bilevel optimality on a nonempty
finite scenario set `S`, assuming second-stage minimum attainment on every nonempty fiber. -/
theorem isTwoLevelBilevelOpt_iff_isReducedBilevelOpt [Nonempty S]
    (hAtt : ∀ s w' v', (Z s w' v').Nonempty → ∃ z₀ ∈ Z s w' v', IsMinOn (f₂ s) (Z s w' v') z₀) :
    IsTwoLevelBilevelOpt P X Z f₁ g₁ f₂ w v z ↔
      IsReducedBilevelOpt P X Z f₁ g₁ f₂ w v z := by
  refine ⟨fun h ↦ ⟨h.feasible.toReduced, fun w' v' z' hRed ↦ ?_⟩,
    IsReducedBilevelOpt.isTwoLevelBilevelOpt⟩
  have hEx : ∀ s, ∃ z₀ ∈ Z s w' (v' s), IsMinOn (f₂ s) (Z s w' (v' s)) z₀ :=
    fun s ↦ hAtt s w' (v' s) ⟨z' s, hRed.mem_secondStage s⟩
  choose zStar hzStarMem hzStarMin using hEx
  have hTwo : IsTwoLevelBilevelFeasible P X Z f₁ f₂ w' v' zStar :=
    ⟨hRed.mem_upper, hRed.2.1, fun s ↦ ⟨hzStarMem s, hzStarMin s⟩⟩
  have hObj1 : twoLevelBilevelObj g₁ f₂ v z ≤ twoLevelBilevelObj g₁ f₂ v' zStar :=
    h.le_of_feasible hTwo
  have hObj2 : twoLevelBilevelObj g₁ f₂ v' zStar ≤ twoLevelBilevelObj g₁ f₂ v' z' := by
    rw [twoLevelBilevelObj_apply, twoLevelBilevelObj_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hMinS : f₂ s (zStar s) ≤ f₂ s (z' s) := hzStarMin s (hRed.mem_secondStage s)
    linarith
  exact hObj1.trans hObj2

end OptAPI

end TwoLevelBilevel

/-! ### Part 2: Optimistic Single-Parameter Evaluation (`SP1` + `SP2`) -/

section SingleParameterEvaluation

variable {V W : Type*}

section SPDefs
variable (X : Set V) (Z : V → Set W) (f₁ g₁ : V → ℝ) (f₂ : W → ℝ) (c₁ : ℝ)

/-- First evaluation subproblem (`SP1`): `v ∈ X` minimizes `f₁` over `X` with optimal value
`c₁ = f₁ v`. -/
def IsSP1Opt (v : V) : Prop := v ∈ X ∧ IsMinOn f₁ X v ∧ c₁ = f₁ v

lemma isSP1Opt_def (v : V) : IsSP1Opt X f₁ c₁ v = (v ∈ X ∧ IsMinOn f₁ X v ∧ c₁ = f₁ v) := rfl

/-- Second evaluation subproblem (`SP2`) feasibility: `v ∈ X`, `f₁ v ≤ c₁`, and `z ∈ Z v`. -/
def IsSP2Feasible (v : V) (z : W) : Prop := v ∈ X ∧ f₁ v ≤ c₁ ∧ z ∈ Z v

lemma isSP2Feasible_def (v : V) (z : W) :
    IsSP2Feasible X Z f₁ c₁ v z = (v ∈ X ∧ f₁ v ≤ c₁ ∧ z ∈ Z v) := rfl

/-- Second evaluation subproblem (`SP2`) optimality: minimizing `g₁ v + f₂ z` over
`IsSP2Feasible X Z f₁ c₁`. -/
def IsSP2Opt (v : V) (z : W) : Prop :=
  IsSP2Feasible X Z f₁ c₁ v z ∧
    ∀ v' z', IsSP2Feasible X Z f₁ c₁ v' z' → g₁ v + f₂ z ≤ g₁ v' + f₂ z'

lemma isSP2Opt_def (v : V) (z : W) :
    IsSP2Opt X Z f₁ g₁ f₂ c₁ v z =
      (IsSP2Feasible X Z f₁ c₁ v z ∧
        ∀ v' z', IsSP2Feasible X Z f₁ c₁ v' z' → g₁ v + f₂ z ≤ g₁ v' + f₂ z') := rfl

end SPDefs

section SPAPI
variable {X : Set V} {Z : V → Set W} {f₁ g₁ : V → ℝ} {f₂ : W → ℝ} {c₁ : ℝ}
  {v₀ v v' : V} {z z' : W}

@[simp, grind =]
lemma isSP1Opt_iff : IsSP1Opt X f₁ c₁ v ↔ v ∈ X ∧ IsMinOn f₁ X v ∧ c₁ = f₁ v := Iff.rfl

/-- Membership projection from `IsSP1Opt`. -/
theorem IsSP1Opt.mem (h : IsSP1Opt X f₁ c₁ v) : v ∈ X := h.1

/-- First-stage optimality projection from `IsSP1Opt`. -/
theorem IsSP1Opt.isMinOn (h : IsSP1Opt X f₁ c₁ v) : IsMinOn f₁ X v := h.2.1

/-- Optimal value equality projection from `IsSP1Opt`. -/
theorem IsSP1Opt.eq_val (h : IsSP1Opt X f₁ c₁ v) : c₁ = f₁ v := h.2.2

@[simp, grind =]
lemma isSP2Feasible_iff :
    IsSP2Feasible X Z f₁ c₁ v z ↔ v ∈ X ∧ f₁ v ≤ c₁ ∧ z ∈ Z v := Iff.rfl

/-- First-stage membership projection from `IsSP2Feasible`. -/
theorem IsSP2Feasible.mem_first (h : IsSP2Feasible X Z f₁ c₁ v z) : v ∈ X := h.1

/-- Objective-cut inequality projection from `IsSP2Feasible`. -/
theorem IsSP2Feasible.le_firstVal (h : IsSP2Feasible X Z f₁ c₁ v z) : f₁ v ≤ c₁ := h.2.1

/-- Second-stage membership projection from `IsSP2Feasible`. -/
theorem IsSP2Feasible.mem_second (h : IsSP2Feasible X Z f₁ c₁ v z) : z ∈ Z v := h.2.2

@[simp, grind =]
lemma isSP2Opt_iff :
    IsSP2Opt X Z f₁ g₁ f₂ c₁ v z ↔
      IsSP2Feasible X Z f₁ c₁ v z ∧
        ∀ v' z', IsSP2Feasible X Z f₁ c₁ v' z' → g₁ v + f₂ z ≤ g₁ v' + f₂ z' := Iff.rfl

/-- Feasibility projection from `IsSP2Opt`. -/
theorem IsSP2Opt.feasible (h : IsSP2Opt X Z f₁ g₁ f₂ c₁ v z) :
    IsSP2Feasible X Z f₁ c₁ v z := h.1

/-- Objective inequality projection from `IsSP2Opt`. -/
theorem IsSP2Opt.le_of_feasible (h : IsSP2Opt X Z f₁ g₁ f₂ c₁ v z)
    (h' : IsSP2Feasible X Z f₁ c₁ v' z') : g₁ v + f₂ z ≤ g₁ v' + f₂ z' := h.2 v' z' h'

/-- Every `SP2` minimizer automatically minimizes `f₂` on `Z v`. -/
theorem IsSP2Opt.isMinOn_second (h : IsSP2Opt X Z f₁ g₁ f₂ c₁ v z) :
    IsMinOn f₂ (Z v) z := by
  intro z' hz'
  exact le_of_add_le_add_left (h.le_of_feasible ⟨h.feasible.mem_first, h.feasible.le_firstVal, hz'⟩)

/-- Equivalence between `SP2` feasibility under `f₁ v ≤ c₁` and first-stage optimality
`IsMinOn f₁ X v`, given any `SP1` witness `v₀ ∈ X` attaining `c₁ = f₁ v₀`. -/
theorem isSP2Feasible_iff_isMinOn_first
    (hv₀ : v₀ ∈ X) (hMin₀ : IsMinOn f₁ X v₀) (hc₁ : c₁ = f₁ v₀) :
    IsSP2Feasible X Z f₁ c₁ v z ↔ v ∈ X ∧ IsMinOn f₁ X v ∧ z ∈ Z v := by
  refine ⟨fun h ↦ ⟨h.1, fun x hx ↦ ?_, h.2.2⟩,
    fun ⟨hv, hMin, hz⟩ ↦ ⟨hv, (hMin hv₀).trans_eq hc₁.symm, hz⟩⟩
  exact (h.2.1.trans_eq hc₁).trans (hMin₀ hx)

/-- `SP2` optimality solves the single-parameter optimistic bilevel evaluation problem. -/
theorem isSP2Opt_iff_optimistic_eval (hSP1 : IsSP1Opt X f₁ c₁ v₀) :
    IsSP2Opt X Z f₁ g₁ f₂ c₁ v z ↔
      (v ∈ X ∧ IsMinOn f₁ X v ∧ z ∈ Z v) ∧
        ∀ v' z', (v' ∈ X ∧ IsMinOn f₁ X v' ∧ z' ∈ Z v') →
          g₁ v + f₂ z ≤ g₁ v' + f₂ z' := by
  have hFeas : ∀ a b, IsSP2Feasible X Z f₁ c₁ a b ↔ a ∈ X ∧ IsMinOn f₁ X a ∧ b ∈ Z a :=
    fun a b ↦ isSP2Feasible_iff_isMinOn_first hSP1.mem hSP1.isMinOn hSP1.eq_val
  simp only [isSP2Opt_iff, hFeas]

/-- Bridge between single-parameter `SP2` optimality and the `Unit`-scenario two-level
optimistic bilevel problem from Part 1. -/
theorem isSP2Opt_iff_isTwoLevelBilevelOpt_unit (hSP1 : IsSP1Opt X f₁ c₁ v₀)
    (hAtt : ∀ v', (Z v').Nonempty → ∃ z₀ ∈ Z v', IsMinOn f₂ (Z v') z₀) :
    IsSP2Opt X Z f₁ g₁ f₂ c₁ v z ↔
      IsTwoLevelBilevelOpt (S := Unit) (Set.univ : Set Unit) (fun _ _ ↦ X) (fun _ _ ↦ Z)
        (fun _ ↦ f₁) (fun _ ↦ g₁) (fun _ ↦ f₂) () (fun _ ↦ v) (fun _ ↦ z) := by
  have hRed := isTwoLevelBilevelOpt_iff_isReducedBilevelOpt
    (S := Unit) (P := (Set.univ : Set Unit)) (X := fun _ _ ↦ X) (Z := fun _ _ ↦ Z)
    (f₁ := fun _ ↦ f₁) (g₁ := fun _ ↦ g₁) (f₂ := fun _ ↦ f₂)
    (w := ()) (v := fun _ ↦ v) (z := fun _ ↦ z) (fun _ _ v' ↦ hAtt v')
  rw [hRed, isSP2Opt_iff_optimistic_eval hSP1, isReducedBilevelOpt_iff]
  constructor
  · rintro ⟨⟨hv, hMin, hz⟩, hOpt⟩
    refine ⟨⟨Set.mem_univ _, fun _ ↦ ⟨hv, hMin⟩, fun _ ↦ hz⟩, fun _ v' z' h' ↦ ?_⟩
    simpa [twoLevelBilevelObj_apply] using
      hOpt (v' ()) (z' ()) ⟨h'.mem_firstStage (), h'.isMinOn_firstStage (), h'.mem_secondStage ()⟩
  · rintro ⟨hFeas, hOpt⟩
    refine ⟨⟨hFeas.mem_firstStage (), hFeas.isMinOn_firstStage (), hFeas.mem_secondStage ()⟩,
      fun v' z' ⟨hv', hMin', hz'⟩ ↦ ?_⟩
    simpa [twoLevelBilevelObj_apply] using
      hOpt () (fun _ ↦ v') (fun _ ↦ z') ⟨Set.mem_univ _, fun _ ↦ ⟨hv', hMin'⟩, fun _ ↦ hz'⟩

/-- Equivalence between `SP2` optimality and two-level single-scenario optimistic bilevel
evaluation under second-stage attainment on `Z`. -/
theorem isSP2Opt_iff_twoLevel_eval (hSP1 : IsSP1Opt X f₁ c₁ v₀)
    (hAtt : ∀ v', (Z v').Nonempty → ∃ z₀ ∈ Z v', IsMinOn f₂ (Z v') z₀) :
    IsSP2Opt X Z f₁ g₁ f₂ c₁ v z ↔
      (v ∈ X ∧ IsMinOn f₁ X v ∧ z ∈ Z v ∧ IsMinOn f₂ (Z v) z) ∧
        ∀ v' z', (v' ∈ X ∧ IsMinOn f₁ X v' ∧ z' ∈ Z v' ∧ IsMinOn f₂ (Z v') z') →
          g₁ v + f₂ z ≤ g₁ v' + f₂ z' := by
  rw [isSP2Opt_iff_isTwoLevelBilevelOpt_unit hSP1 hAtt, isTwoLevelBilevelOpt_iff]
  constructor
  · rintro ⟨hFeas, hOpt⟩
    refine ⟨⟨hFeas.mem_firstStage (), hFeas.isMinOn_firstStage (),
      hFeas.mem_secondStage (), hFeas.isMinOn_secondStage ()⟩,
      fun v' z' ⟨hv', hMin1', hz', hMin2'⟩ ↦ ?_⟩
    simpa [twoLevelBilevelObj_apply] using
      hOpt () (fun _ ↦ v') (fun _ ↦ z')
        ⟨Set.mem_univ _, fun _ ↦ ⟨hv', hMin1'⟩, fun _ ↦ ⟨hz', hMin2'⟩⟩
  · rintro ⟨⟨hv, hMin1, hz, hMin2⟩, hOpt⟩
    refine ⟨⟨Set.mem_univ _, fun _ ↦ ⟨hv, hMin1⟩, fun _ ↦ ⟨hz, hMin2⟩⟩,
      fun _ v' z' h' ↦ ?_⟩
    simpa [twoLevelBilevelObj_apply] using
      hOpt (v' ()) (z' ())
        ⟨h'.mem_firstStage (), h'.isMinOn_firstStage (),
          h'.mem_secondStage (), h'.isMinOn_secondStage ()⟩

end SPAPI

end SingleParameterEvaluation

/-! ### Part 3: Mixed Equality-Inequality LP KKT & Big-$M$ Complementarity -/

section MixedLPAndBigM

section MixedLPDefs
variable {m₁ m₂ n : Type*} [Fintype n]

/-- Feasibility for a mixed equality-inequality linear program:
`Aeq *ᵥ y = beq` and `Aineq *ᵥ y ≤ bineq`. -/
def IsMixedLPFeasible (Aeq : Matrix m₁ n ℝ) (beq : m₁ → ℝ)
    (Aineq : Matrix m₂ n ℝ) (bineq : m₂ → ℝ) (y : n → ℝ) : Prop :=
  Aeq *ᵥ y = beq ∧ Aineq *ᵥ y ≤ bineq

lemma isMixedLPFeasible_def (Aeq : Matrix m₁ n ℝ) (beq : m₁ → ℝ)
    (Aineq : Matrix m₂ n ℝ) (bineq : m₂ → ℝ) (y : n → ℝ) :
    IsMixedLPFeasible Aeq beq Aineq bineq y = (Aeq *ᵥ y = beq ∧ Aineq *ᵥ y ≤ bineq) := rfl

/-- Global primal optimality for a mixed equality-inequality linear program
`min {c ⬝ᵥ y | Aeq *ᵥ y = beq, Aineq *ᵥ y ≤ bineq}`. -/
def IsMixedLPOpt (Aeq : Matrix m₁ n ℝ) (beq : m₁ → ℝ)
    (Aineq : Matrix m₂ n ℝ) (bineq : m₂ → ℝ) (c y : n → ℝ) : Prop :=
  IsMixedLPFeasible Aeq beq Aineq bineq y ∧
    ∀ y', IsMixedLPFeasible Aeq beq Aineq bineq y' → c ⬝ᵥ y ≤ c ⬝ᵥ y'

lemma isMixedLPOpt_def (Aeq : Matrix m₁ n ℝ) (beq : m₁ → ℝ)
    (Aineq : Matrix m₂ n ℝ) (bineq : m₂ → ℝ) (c y : n → ℝ) :
    IsMixedLPOpt Aeq beq Aineq bineq c y =
      (IsMixedLPFeasible Aeq beq Aineq bineq y ∧
        ∀ y', IsMixedLPFeasible Aeq beq Aineq bineq y' → c ⬝ᵥ y ≤ c ⬝ᵥ y') := rfl

/-- Karush–Kuhn–Tucker optimality conditions for a mixed equality-inequality LP with equality
multipliers `μ` and nonnegative inequality multipliers `ν`. -/
def IsMixedLPKKT [Fintype m₁] [Fintype m₂]
    (Aeq : Matrix m₁ n ℝ) (beq : m₁ → ℝ) (Aineq : Matrix m₂ n ℝ) (bineq : m₂ → ℝ)
    (c y : n → ℝ) (μ : m₁ → ℝ) (ν : m₂ → ℝ) : Prop :=
  IsMixedLPFeasible Aeq beq Aineq bineq y ∧
    (∀ i, 0 ≤ ν i) ∧
    (∀ i, ν i * ((Aineq *ᵥ y) i - bineq i) = 0) ∧
    c + Aeqᵀ *ᵥ μ + Aineqᵀ *ᵥ ν = 0

lemma isMixedLPKKT_def [Fintype m₁] [Fintype m₂]
    (Aeq : Matrix m₁ n ℝ) (beq : m₁ → ℝ) (Aineq : Matrix m₂ n ℝ) (bineq : m₂ → ℝ)
    (c y : n → ℝ) (μ : m₁ → ℝ) (ν : m₂ → ℝ) :
    IsMixedLPKKT Aeq beq Aineq bineq c y μ ν =
      (IsMixedLPFeasible Aeq beq Aineq bineq y ∧
        (∀ i, 0 ≤ ν i) ∧
        (∀ i, ν i * ((Aineq *ᵥ y) i - bineq i) = 0) ∧
        c + Aeqᵀ *ᵥ μ + Aineqᵀ *ᵥ ν = 0) := rfl

section MixedLPAPI
variable {Aeq : Matrix m₁ n ℝ} {beq : m₁ → ℝ} {Aineq : Matrix m₂ n ℝ} {bineq : m₂ → ℝ}
  {c y y' : n → ℝ}

@[simp, grind =]
lemma isMixedLPFeasible_iff :
    IsMixedLPFeasible Aeq beq Aineq bineq y ↔ Aeq *ᵥ y = beq ∧ Aineq *ᵥ y ≤ bineq := Iff.rfl

/-- Equality constraint projection from `IsMixedLPFeasible`. -/
theorem IsMixedLPFeasible.eq (h : IsMixedLPFeasible Aeq beq Aineq bineq y) :
    Aeq *ᵥ y = beq := h.1

/-- Inequality constraint projection from `IsMixedLPFeasible`. -/
theorem IsMixedLPFeasible.ineq (h : IsMixedLPFeasible Aeq beq Aineq bineq y) :
    Aineq *ᵥ y ≤ bineq := h.2

@[simp, grind =]
lemma isMixedLPOpt_iff :
    IsMixedLPOpt Aeq beq Aineq bineq c y ↔
      IsMixedLPFeasible Aeq beq Aineq bineq y ∧
        ∀ y', IsMixedLPFeasible Aeq beq Aineq bineq y' → c ⬝ᵥ y ≤ c ⬝ᵥ y' := Iff.rfl

/-- Primal feasibility projection from `IsMixedLPOpt`. -/
theorem IsMixedLPOpt.feasible (h : IsMixedLPOpt Aeq beq Aineq bineq c y) :
    IsMixedLPFeasible Aeq beq Aineq bineq y := h.1

/-- Optimality inequality projection from `IsMixedLPOpt`. -/
theorem IsMixedLPOpt.le_of_feasible (h : IsMixedLPOpt Aeq beq Aineq bineq c y)
    (h' : IsMixedLPFeasible Aeq beq Aineq bineq y') : c ⬝ᵥ y ≤ c ⬝ᵥ y' := h.2 y' h'

section KKTAPI
variable [Fintype m₁] [Fintype m₂] {μ : m₁ → ℝ} {ν : m₂ → ℝ}

@[simp, grind =]
lemma isMixedLPKKT_iff :
    IsMixedLPKKT Aeq beq Aineq bineq c y μ ν ↔
      IsMixedLPFeasible Aeq beq Aineq bineq y ∧
        (∀ i, 0 ≤ ν i) ∧
        (∀ i, ν i * ((Aineq *ᵥ y) i - bineq i) = 0) ∧
        c + Aeqᵀ *ᵥ μ + Aineqᵀ *ᵥ ν = 0 := Iff.rfl

/-- Primal feasibility projection from `IsMixedLPKKT`. -/
theorem IsMixedLPKKT.feasible (h : IsMixedLPKKT Aeq beq Aineq bineq c y μ ν) :
    IsMixedLPFeasible Aeq beq Aineq bineq y := h.1

/-- Nonnegativity projection for inequality multipliers from `IsMixedLPKKT`. -/
theorem IsMixedLPKKT.nu_nonneg (h : IsMixedLPKKT Aeq beq Aineq bineq c y μ ν) (i : m₂) :
    0 ≤ ν i := h.2.1 i

/-- Complementary slackness projection from `IsMixedLPKKT`. -/
theorem IsMixedLPKKT.comp_slack (h : IsMixedLPKKT Aeq beq Aineq bineq c y μ ν) (i : m₂) :
    ν i * ((Aineq *ᵥ y) i - bineq i) = 0 := h.2.2.1 i

/-- Dual stationarity equation projection from `IsMixedLPKKT`. -/
theorem IsMixedLPKKT.stationarity (h : IsMixedLPKKT Aeq beq Aineq bineq c y μ ν) :
    c + Aeqᵀ *ᵥ μ + Aineqᵀ *ᵥ ν = 0 := h.2.2.2

/-- Strong-duality objective identity `c ⬝ᵥ y = -(beq ⬝ᵥ μ + bineq ⬝ᵥ ν)` at a KKT pair. -/
theorem IsMixedLPKKT.dotProduct_eq (h : IsMixedLPKKT Aeq beq Aineq bineq c y μ ν) :
    c ⬝ᵥ y = -(beq ⬝ᵥ μ + bineq ⬝ᵥ ν) := by
  have hStat := congrArg (· ⬝ᵥ y) h.stationarity
  simp only [add_dotProduct, zero_dotProduct] at hStat
  have hEq : (Aeqᵀ *ᵥ μ) ⬝ᵥ y = beq ⬝ᵥ μ := by
    rw [dotProduct_comm _ y, dotProduct_transpose_mulVec, h.feasible.eq, dotProduct_comm]
  have hIneq : (Aineqᵀ *ᵥ ν) ⬝ᵥ y = bineq ⬝ᵥ ν := by
    rw [dotProduct_comm _ y, dotProduct_transpose_mulVec]
    have hComp : ν ⬝ᵥ (Aineq *ᵥ y) - ν ⬝ᵥ bineq = 0 := by
      rw [← dotProduct_sub]
      exact Finset.sum_eq_zero fun i _ ↦ h.comp_slack i
    rw [dotProduct_comm ν (Aineq *ᵥ y), dotProduct_comm ν bineq] at hComp
    rw [dotProduct_comm ν (Aineq *ᵥ y)]
    linarith
  linarith

end KKTAPI
end MixedLPAPI
end MixedLPDefs

section MixedLPKKTBridge

private def stackedMixedMatrix {m₁ m₂ n : Type*} (Aeq : Matrix m₁ n ℝ)
    (Aineq : Matrix m₂ n ℝ) : Matrix ((m₁ ⊕ m₁) ⊕ m₂) n ℝ :=
  Matrix.of fun r j ↦
    match r with
    | .inl (.inl i) => Aeq i j
    | .inl (.inr i) => -Aeq i j
    | .inr i => Aineq i j

private def stackedMixedRhs {m₁ m₂ : Type*} (beq : m₁ → ℝ) (bineq : m₂ → ℝ) :
    (m₁ ⊕ m₁) ⊕ m₂ → ℝ :=
  Sum.elim (Sum.elim beq (-beq)) bineq

private lemma isQPFeasible_stackedMixed_iff {m₁ m₂ n : Type*} [Fintype n]
    (Aeq : Matrix m₁ n ℝ) (beq : m₁ → ℝ) (Aineq : Matrix m₂ n ℝ) (bineq : m₂ → ℝ)
    (y : n → ℝ) :
    Optimization.IsQPFeasible (stackedMixedMatrix Aeq Aineq) (stackedMixedRhs beq bineq) y ↔
      IsMixedLPFeasible Aeq beq Aineq bineq y := by
  rw [Optimization.isQPFeasible_iff, isMixedLPFeasible_iff]
  constructor
  · intro h
    refine ⟨funext fun i ↦ le_antisymm ?_ ?_, fun i ↦ ?_⟩
    · simpa [stackedMixedMatrix, stackedMixedRhs, mulVec, dotProduct] using h (.inl (.inl i))
    · have hNeg := h (.inl (.inr i))
      simp only [stackedMixedMatrix, stackedMixedRhs, mulVec, dotProduct, Matrix.of_apply,
        Sum.elim_inl, neg_mul, Finset.sum_neg_distrib] at hNeg
      exact neg_le_neg_iff.mp hNeg
    · simpa [stackedMixedMatrix, stackedMixedRhs, mulVec, dotProduct] using h (.inr i)
  · rintro ⟨hEq, hIneq⟩ ((i | i) | i)
    · simpa [stackedMixedMatrix, stackedMixedRhs, mulVec, dotProduct] using (congrFun hEq i).le
    · simp only [stackedMixedMatrix, stackedMixedRhs, mulVec, dotProduct, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      exact neg_le_neg_iff.mpr (congrFun hEq i).ge
    · simpa [stackedMixedMatrix, stackedMixedRhs, mulVec, dotProduct] using hIneq i

private lemma stackedMixed_transpose_mulVec {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (Aeq : Matrix m₁ n ℝ) (Aineq : Matrix m₂ n ℝ) (lam : (m₁ ⊕ m₁) ⊕ m₂ → ℝ) :
    (stackedMixedMatrix Aeq Aineq)ᵀ *ᵥ lam =
      Aeqᵀ *ᵥ (fun i ↦ lam (.inl (.inl i)) - lam (.inl (.inr i))) +
        Aineqᵀ *ᵥ (fun i ↦ lam (.inr i)) := by
  ext j
  simp only [Pi.add_apply, mulVec, dotProduct, Matrix.transpose_apply, stackedMixedMatrix,
    Matrix.of_apply, Fintype.sum_sum_type, neg_mul, Finset.sum_neg_distrib, mul_sub,
    Finset.sum_sub_distrib]
  ring

/-- Exact KKT characterization of global primal optimality for mixed equality-inequality linear
programs over finite index types, proved by stacking `(Aeq, -Aeq, Aineq)` into
`Optimization.isQPPrimalOpt_iff_exists_isQPKKT` with zero Hessian (`μ = ν⁺ - ν⁻`). -/
theorem isMixedLPOpt_iff_exists_isMixedLPKKT {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (Aeq : Matrix m₁ n ℝ) (beq : m₁ → ℝ) (Aineq : Matrix m₂ n ℝ) (bineq : m₂ → ℝ)
    (c y : n → ℝ) :
    IsMixedLPOpt Aeq beq Aineq bineq c y ↔
      ∃ (μ : m₁ → ℝ) (ν : m₂ → ℝ), IsMixedLPKKT Aeq beq Aineq bineq c y μ ν := by
  have hOpt :
      IsMixedLPOpt Aeq beq Aineq bineq c y ↔
        Optimization.IsQPPrimalOpt (0 : Matrix n n ℝ) c
          (stackedMixedMatrix Aeq Aineq) (stackedMixedRhs beq bineq) y := by
    simp only [isMixedLPOpt_iff, Optimization.isQPPrimalOpt_iff, Optimization.qpObj_zero_hessian,
      isQPFeasible_stackedMixed_iff]
  rw [hOpt, Optimization.isQPPrimalOpt_iff_exists_isQPKKT Matrix.PosSemidef.zero]
  constructor
  · rintro ⟨lam, hKKT⟩
    let μ : m₁ → ℝ := fun i ↦ lam (.inl (.inl i)) - lam (.inl (.inr i))
    let ν : m₂ → ℝ := fun i ↦ lam (.inr i)
    refine ⟨μ, ν, (isQPFeasible_stackedMixed_iff Aeq beq Aineq bineq y).mp hKKT.feasible,
      fun i ↦ hKKT.lam_nonneg (.inr i), fun i ↦ ?_, ?_⟩
    · simpa [ν, stackedMixedMatrix, stackedMixedRhs, mulVec, dotProduct] using
        hKKT.comp_slack (.inr i)
    · have hStat := hKKT.stationarity
      rw [Matrix.zero_mulVec, add_zero, stackedMixed_transpose_mulVec] at hStat
      simpa [μ, ν, add_assoc] using hStat
  · rintro ⟨μ, ν, hFeas, hNu, hComp, hStat⟩
    let lam : (m₁ ⊕ m₁) ⊕ m₂ → ℝ :=
      Sum.elim (Sum.elim (fun i ↦ max (μ i) 0) (fun i ↦ max (-μ i) 0)) ν
    refine ⟨lam, ?_⟩
    rw [Optimization.isQPKKT_iff]
    refine ⟨(isQPFeasible_stackedMixed_iff Aeq beq Aineq bineq y).mpr hFeas, ?_, ?_, ?_⟩
    · rintro ((i | i) | i)
      · exact le_max_right _ _
      · exact le_max_right _ _
      · exact hNu i
    · rintro ((i | i) | i)
      · have hRow : (stackedMixedMatrix Aeq Aineq *ᵥ y) (.inl (.inl i)) = (Aeq *ᵥ y) i := by
          simp [stackedMixedMatrix, mulVec, dotProduct]
        have hEq : (Aeq *ᵥ y) i = beq i := congrFun hFeas.eq i
        simp [stackedMixedRhs, hRow, hEq]
      · have hRow : (stackedMixedMatrix Aeq Aineq *ᵥ y) (.inl (.inr i)) = -(Aeq *ᵥ y) i := by
          simp [stackedMixedMatrix, mulVec, dotProduct, Finset.sum_neg_distrib]
        have hEq : (Aeq *ᵥ y) i = beq i := congrFun hFeas.eq i
        simp [stackedMixedRhs, hRow, hEq]
      · simpa [lam, stackedMixedMatrix, stackedMixedRhs, mulVec, dotProduct] using hComp i
    · rw [Matrix.zero_mulVec, add_zero, stackedMixed_transpose_mulVec]
      have hMu : (fun i : m₁ ↦ lam (.inl (.inl i)) - lam (.inl (.inr i))) = μ := by
        ext i
        dsimp [lam]
        rcases le_total 0 (μ i) with hi | hi
        · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
        · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_sub, neg_neg]
      have hNuEq : (fun i : m₂ ↦ lam (.inr i)) = ν := rfl
      rw [hMu, hNuEq, ← add_assoc]
      exact hStat

end MixedLPKKTBridge

section BigMComplementarity

/-- Big-$M$ complementarity linearization of `0 ≤ ν`, `0 ≤ s`, `ν * s = 0` via binary indicator
`β ∈ {0, 1}` and upper bounds `M₁, M₂`: `ν ≤ M₁ * β` and `s ≤ M₂ * (1 - β)`. -/
def IsComplementarityBigM (M₁ M₂ ν s β : ℝ) : Prop :=
  0 ≤ ν ∧ 0 ≤ s ∧ Optimization.IsBinary β ∧ ν ≤ M₁ * β ∧ s ≤ M₂ * (1 - β)

lemma isComplementarityBigM_def (M₁ M₂ ν s β : ℝ) :
    IsComplementarityBigM M₁ M₂ ν s β =
      (0 ≤ ν ∧ 0 ≤ s ∧ Optimization.IsBinary β ∧ ν ≤ M₁ * β ∧ s ≤ M₂ * (1 - β)) := rfl

@[simp, grind =]
lemma isComplementarityBigM_iff {M₁ M₂ ν s β : ℝ} :
    IsComplementarityBigM M₁ M₂ ν s β ↔
      0 ≤ ν ∧ 0 ≤ s ∧ Optimization.IsBinary β ∧ ν ≤ M₁ * β ∧ s ≤ M₂ * (1 - β) := Iff.rfl

/-- Nonnegativity of `ν` from `IsComplementarityBigM`. -/
theorem IsComplementarityBigM.nu_nonneg {M₁ M₂ ν s β : ℝ}
    (h : IsComplementarityBigM M₁ M₂ ν s β) : 0 ≤ ν := h.1

/-- Nonnegativity of `s` from `IsComplementarityBigM`. -/
theorem IsComplementarityBigM.s_nonneg {M₁ M₂ ν s β : ℝ}
    (h : IsComplementarityBigM M₁ M₂ ν s β) : 0 ≤ s := h.2.1

/-- Binarity of `β` from `IsComplementarityBigM`. -/
theorem IsComplementarityBigM.isBinary {M₁ M₂ ν s β : ℝ}
    (h : IsComplementarityBigM M₁ M₂ ν s β) : Optimization.IsBinary β := h.2.2.1

/-- Upper bound `ν ≤ M₁ * β` from `IsComplementarityBigM`. -/
theorem IsComplementarityBigM.le_left {M₁ M₂ ν s β : ℝ}
    (h : IsComplementarityBigM M₁ M₂ ν s β) : ν ≤ M₁ * β := h.2.2.2.1

/-- Upper bound `s ≤ M₂ * (1 - β)` from `IsComplementarityBigM`. -/
theorem IsComplementarityBigM.le_right {M₁ M₂ ν s β : ℝ}
    (h : IsComplementarityBigM M₁ M₂ ν s β) : s ≤ M₂ * (1 - β) := h.2.2.2.2

/-- Soundness of Big-$M$ complementarity: every Big-$M$ feasible tuple satisfies `ν * s = 0`,
unconditionally on `M₁` and `M₂`. -/
theorem IsComplementarityBigM.mul_eq_zero {M₁ M₂ ν s β : ℝ}
    (h : IsComplementarityBigM M₁ M₂ ν s β) : ν * s = 0 := by
  rcases h.isBinary with rfl | rfl
  · have hν : ν = 0 := le_antisymm (by simpa using h.le_left) h.nu_nonneg
    simp [hν]
  · have hs : s = 0 := le_antisymm (by simpa using h.le_right) h.s_nonneg
    simp [hs]

/-- Exact equivalence between complementarity `0 ≤ ν ∧ 0 ≤ s ∧ ν * s = 0` and Big-$M$
linearization under valid upper bounds `ν ≤ M₁` and `s ≤ M₂`. -/
theorem exists_isComplementarityBigM_iff {M₁ M₂ ν s : ℝ}
    (hνM : ν ≤ M₁) (hsM : s ≤ M₂) :
    (0 ≤ ν ∧ 0 ≤ s ∧ ν * s = 0) ↔ ∃ β : ℝ, IsComplementarityBigM M₁ M₂ ν s β := by
  refine ⟨fun ⟨hν, hs, hMul⟩ ↦ ?_, fun ⟨β, h⟩ ↦ ⟨h.nu_nonneg, h.s_nonneg, h.mul_eq_zero⟩⟩
  rcases mul_eq_zero.mp hMul with rfl | rfl
  · exact ⟨0, hν, hs, Optimization.isBinary_zero, by simp, by simp [hsM]⟩
  · exact ⟨1, hν, hs, Optimization.isBinary_one, by simp [hνM], by simp⟩

end BigMComplementarity

end MixedLPAndBigM

/-! ### Part 4: High-Point Master Problem & C&CG Bounding -/

section CcgMaster

section MasterDefs
variable {S E U W dB dC m₁ m₂ : Type*} [Fintype dB] [Fintype dC] [Fintype m₁] [Fintype m₂]

/-- Feasibility predicate for the high-point column-and-constraint generation (C&CG) master
problem over an enumerated binary table `xEv : S → E → (dB → ℝ)`, duplicated lower-level
decisions `(xDv, yDv)`, generated continuous decisions `yGv` with mixed-LP KKT multipliers
`(μ, ν)` at `xEv s e`, and optimistic objective cuts. -/
def IsCcgMasterFeasible
    (P : Set U) (BinDom : Set (dB → ℝ))
    (Z : S → U → ((dB → ℝ) × (dC → ℝ)) → Set W)
    (Aeq : S → Matrix m₁ dC ℝ) (beq : S → U → (dB → ℝ) → (m₁ → ℝ))
    (Aineq : S → Matrix m₂ dC ℝ) (bineq : S → U → (dB → ℝ) → (m₂ → ℝ))
    (b : S → dB → ℝ) (c : S → dC → ℝ)
    (xEv : S → E → (dB → ℝ))
    (w : U) (xDv : S → dB → ℝ) (yDv : S → dC → ℝ) (z : S → W)
    (yGv : S → E → (dC → ℝ)) (μ : S → E → (m₁ → ℝ)) (ν : S → E → (m₂ → ℝ)) : Prop :=
  w ∈ P ∧
    (∀ s, xDv s ∈ BinDom ∧
      IsMixedLPFeasible (Aeq s) (beq s w (xDv s)) (Aineq s) (bineq s w (xDv s)) (yDv s)) ∧
    (∀ s, z s ∈ Z s w (xDv s, yDv s)) ∧
    (∀ s e, IsMixedLPKKT (Aeq s) (beq s w (xEv s e)) (Aineq s) (bineq s w (xEv s e))
      (c s) (yGv s e) (μ s e) (ν s e)) ∧
    (∀ s e, b s ⬝ᵥ xDv s + c s ⬝ᵥ yDv s ≤ b s ⬝ᵥ xEv s e + c s ⬝ᵥ yGv s e)

section MasterFeasAPI
variable {P : Set U} {BinDom : Set (dB → ℝ)}
  {Z : S → U → ((dB → ℝ) × (dC → ℝ)) → Set W}
  {Aeq : S → Matrix m₁ dC ℝ} {beq : S → U → (dB → ℝ) → (m₁ → ℝ)}
  {Aineq : S → Matrix m₂ dC ℝ} {bineq : S → U → (dB → ℝ) → (m₂ → ℝ)}
  {b : S → dB → ℝ} {c : S → dC → ℝ} {xEv : S → E → (dB → ℝ)}
  {w : U} {xDv : S → dB → ℝ} {yDv : S → dC → ℝ} {z : S → W}
  {yGv : S → E → (dC → ℝ)} {μ : S → E → (m₁ → ℝ)} {ν : S → E → (m₂ → ℝ)}

lemma isCcgMasterFeasible_def
    (P : Set U) (BinDom : Set (dB → ℝ))
    (Z : S → U → ((dB → ℝ) × (dC → ℝ)) → Set W)
    (Aeq : S → Matrix m₁ dC ℝ) (beq : S → U → (dB → ℝ) → (m₁ → ℝ))
    (Aineq : S → Matrix m₂ dC ℝ) (bineq : S → U → (dB → ℝ) → (m₂ → ℝ))
    (b : S → dB → ℝ) (c : S → dC → ℝ) (xEv : S → E → (dB → ℝ))
    (w : U) (xDv : S → dB → ℝ) (yDv : S → dC → ℝ) (z : S → W)
    (yGv : S → E → (dC → ℝ)) (μ : S → E → (m₁ → ℝ)) (ν : S → E → (m₂ → ℝ)) :
    IsCcgMasterFeasible P BinDom Z Aeq beq Aineq bineq b c xEv w xDv yDv z yGv μ ν =
      (w ∈ P ∧
        (∀ s, xDv s ∈ BinDom ∧
          IsMixedLPFeasible (Aeq s) (beq s w (xDv s)) (Aineq s) (bineq s w (xDv s)) (yDv s)) ∧
        (∀ s, z s ∈ Z s w (xDv s, yDv s)) ∧
        (∀ s e, IsMixedLPKKT (Aeq s) (beq s w (xEv s e)) (Aineq s) (bineq s w (xEv s e))
          (c s) (yGv s e) (μ s e) (ν s e)) ∧
        (∀ s e, b s ⬝ᵥ xDv s + c s ⬝ᵥ yDv s ≤ b s ⬝ᵥ xEv s e + c s ⬝ᵥ yGv s e)) := rfl

@[simp, grind =]
lemma isCcgMasterFeasible_iff :
    IsCcgMasterFeasible P BinDom Z Aeq beq Aineq bineq b c xEv w xDv yDv z yGv μ ν ↔
      w ∈ P ∧
        (∀ s, xDv s ∈ BinDom ∧
          IsMixedLPFeasible (Aeq s) (beq s w (xDv s)) (Aineq s) (bineq s w (xDv s)) (yDv s)) ∧
        (∀ s, z s ∈ Z s w (xDv s, yDv s)) ∧
        (∀ s e, IsMixedLPKKT (Aeq s) (beq s w (xEv s e)) (Aineq s) (bineq s w (xEv s e))
          (c s) (yGv s e) (μ s e) (ν s e)) ∧
        (∀ s e, b s ⬝ᵥ xDv s + c s ⬝ᵥ yDv s ≤ b s ⬝ᵥ xEv s e + c s ⬝ᵥ yGv s e) := Iff.rfl

/-- Upper-level feasibility projection from `IsCcgMasterFeasible`. -/
theorem IsCcgMasterFeasible.mem_upper
    (h : IsCcgMasterFeasible P BinDom Z Aeq beq Aineq bineq b c xEv w xDv yDv z yGv μ ν) :
    w ∈ P := h.1

/-- Binary-domain membership projection from `IsCcgMasterFeasible`. -/
theorem IsCcgMasterFeasible.mem_binDom
    (h : IsCcgMasterFeasible P BinDom Z Aeq beq Aineq bineq b c xEv w xDv yDv z yGv μ ν)
    (s : S) : xDv s ∈ BinDom := (h.2.1 s).1

/-- Mixed-LP feasibility projection for duplicated continuous decisions from
`IsCcgMasterFeasible`. -/
theorem IsCcgMasterFeasible.mixedLPFeasible
    (h : IsCcgMasterFeasible P BinDom Z Aeq beq Aineq bineq b c xEv w xDv yDv z yGv μ ν)
    (s : S) :
    IsMixedLPFeasible (Aeq s) (beq s w (xDv s)) (Aineq s) (bineq s w (xDv s)) (yDv s) :=
  (h.2.1 s).2

/-- Second-stage membership projection from `IsCcgMasterFeasible`. -/
theorem IsCcgMasterFeasible.mem_secondStage
    (h : IsCcgMasterFeasible P BinDom Z Aeq beq Aineq bineq b c xEv w xDv yDv z yGv μ ν)
    (s : S) : z s ∈ Z s w (xDv s, yDv s) := h.2.2.1 s

/-- KKT projection at enumerated binary `xEv s e` from `IsCcgMasterFeasible`. -/
theorem IsCcgMasterFeasible.isMixedLPKKT
    (h : IsCcgMasterFeasible P BinDom Z Aeq beq Aineq bineq b c xEv w xDv yDv z yGv μ ν)
    (s : S) (e : E) :
    IsMixedLPKKT (Aeq s) (beq s w (xEv s e)) (Aineq s) (bineq s w (xEv s e))
      (c s) (yGv s e) (μ s e) (ν s e) := h.2.2.2.1 s e

/-- Objective cut projection from `IsCcgMasterFeasible`. -/
theorem IsCcgMasterFeasible.objCut
    (h : IsCcgMasterFeasible P BinDom Z Aeq beq Aineq bineq b c xEv w xDv yDv z yGv μ ν)
    (s : S) (e : E) :
    b s ⬝ᵥ xDv s + c s ⬝ᵥ yDv s ≤ b s ⬝ᵥ xEv s e + c s ⬝ᵥ yGv s e := h.2.2.2.2 s e

end MasterFeasAPI
end MasterDefs

section MasterObj
variable {S W dB dC : Type*} [Fintype S]

/-- Objective of the high-point C&CG master problem, equal to `twoLevelBilevelObj` evaluated at
`(fun s ↦ (xDv s, yDv s), z)`. -/
noncomputable def ccgMasterObj
    (g₁ : S → ((dB → ℝ) × (dC → ℝ)) → ℝ) (f₂ : S → W → ℝ)
    (xDv : S → dB → ℝ) (yDv : S → dC → ℝ) (z : S → W) : ℝ :=
  twoLevelBilevelObj g₁ f₂ (fun s ↦ (xDv s, yDv s)) z

lemma ccgMasterObj_def
    (g₁ : S → ((dB → ℝ) × (dC → ℝ)) → ℝ) (f₂ : S → W → ℝ)
    (xDv : S → dB → ℝ) (yDv : S → dC → ℝ) (z : S → W) :
    ccgMasterObj g₁ f₂ xDv yDv z = twoLevelBilevelObj g₁ f₂ (fun s ↦ (xDv s, yDv s)) z := rfl

@[simp, grind =]
lemma ccgMasterObj_apply
    (g₁ : S → ((dB → ℝ) × (dC → ℝ)) → ℝ) (f₂ : S → W → ℝ)
    (xDv : S → dB → ℝ) (yDv : S → dC → ℝ) (z : S → W) :
    ccgMasterObj g₁ f₂ xDv yDv z = twoLevelBilevelObj g₁ f₂ (fun s ↦ (xDv s, yDv s)) z := rfl

end MasterObj

section MasterOpt
variable {S E U W dB dC m₁ m₂ : Type*} [Fintype S] [Fintype dB] [Fintype dC]
  [Fintype m₁] [Fintype m₂]
  {P : Set U} {BinDom : Set (dB → ℝ)}
  {Z : S → U → ((dB → ℝ) × (dC → ℝ)) → Set W}
  {Aeq : S → Matrix m₁ dC ℝ} {beq : S → U → (dB → ℝ) → (m₁ → ℝ)}
  {Aineq : S → Matrix m₂ dC ℝ} {bineq : S → U → (dB → ℝ) → (m₂ → ℝ)}
  {b : S → dB → ℝ} {c : S → dC → ℝ}
  {g₁ : S → ((dB → ℝ) × (dC → ℝ)) → ℝ} {f₂ : S → W → ℝ}
  {xEv : S → E → (dB → ℝ)}
  {w w' : U} {xDv xDv' : S → dB → ℝ} {yDv yDv' : S → dC → ℝ} {z z' : S → W}
  {yGv yGv' : S → E → (dC → ℝ)} {μ μ' : S → E → (m₁ → ℝ)} {ν ν' : S → E → (m₂ → ℝ)}

/-- Global optimality for the high-point C&CG master problem wrt `ccgMasterObj`. -/
def IsCcgMasterOpt
    (P : Set U) (BinDom : Set (dB → ℝ))
    (Z : S → U → ((dB → ℝ) × (dC → ℝ)) → Set W)
    (Aeq : S → Matrix m₁ dC ℝ) (beq : S → U → (dB → ℝ) → (m₁ → ℝ))
    (Aineq : S → Matrix m₂ dC ℝ) (bineq : S → U → (dB → ℝ) → (m₂ → ℝ))
    (b : S → dB → ℝ) (c : S → dC → ℝ)
    (g₁ : S → ((dB → ℝ) × (dC → ℝ)) → ℝ) (f₂ : S → W → ℝ)
    (xEv : S → E → (dB → ℝ))
    (w : U) (xDv : S → dB → ℝ) (yDv : S → dC → ℝ) (z : S → W)
    (yGv : S → E → (dC → ℝ)) (μ : S → E → (m₁ → ℝ)) (ν : S → E → (m₂ → ℝ)) : Prop :=
  IsCcgMasterFeasible P BinDom Z Aeq beq Aineq bineq b c xEv w xDv yDv z yGv μ ν ∧
    ∀ w' xDv' yDv' z' yGv' μ' ν',
      IsCcgMasterFeasible P BinDom Z Aeq beq Aineq bineq b c xEv
        w' xDv' yDv' z' yGv' μ' ν' →
      ccgMasterObj g₁ f₂ xDv yDv z ≤ ccgMasterObj g₁ f₂ xDv' yDv' z'

lemma isCcgMasterOpt_def
    (P : Set U) (BinDom : Set (dB → ℝ))
    (Z : S → U → ((dB → ℝ) × (dC → ℝ)) → Set W)
    (Aeq : S → Matrix m₁ dC ℝ) (beq : S → U → (dB → ℝ) → (m₁ → ℝ))
    (Aineq : S → Matrix m₂ dC ℝ) (bineq : S → U → (dB → ℝ) → (m₂ → ℝ))
    (b : S → dB → ℝ) (c : S → dC → ℝ)
    (g₁ : S → ((dB → ℝ) × (dC → ℝ)) → ℝ) (f₂ : S → W → ℝ)
    (xEv : S → E → (dB → ℝ))
    (w : U) (xDv : S → dB → ℝ) (yDv : S → dC → ℝ) (z : S → W)
    (yGv : S → E → (dC → ℝ)) (μ : S → E → (m₁ → ℝ)) (ν : S → E → (m₂ → ℝ)) :
    IsCcgMasterOpt P BinDom Z Aeq beq Aineq bineq b c g₁ f₂ xEv w xDv yDv z yGv μ ν =
      (IsCcgMasterFeasible P BinDom Z Aeq beq Aineq bineq b c xEv w xDv yDv z yGv μ ν ∧
        ∀ w' xDv' yDv' z' yGv' μ' ν',
          IsCcgMasterFeasible P BinDom Z Aeq beq Aineq bineq b c xEv
            w' xDv' yDv' z' yGv' μ' ν' →
          ccgMasterObj g₁ f₂ xDv yDv z ≤ ccgMasterObj g₁ f₂ xDv' yDv' z') := rfl

@[simp, grind =]
lemma isCcgMasterOpt_iff :
    IsCcgMasterOpt P BinDom Z Aeq beq Aineq bineq b c g₁ f₂ xEv w xDv yDv z yGv μ ν ↔
      IsCcgMasterFeasible P BinDom Z Aeq beq Aineq bineq b c xEv w xDv yDv z yGv μ ν ∧
        ∀ w' xDv' yDv' z' yGv' μ' ν',
          IsCcgMasterFeasible P BinDom Z Aeq beq Aineq bineq b c xEv
            w' xDv' yDv' z' yGv' μ' ν' →
          ccgMasterObj g₁ f₂ xDv yDv z ≤ ccgMasterObj g₁ f₂ xDv' yDv' z' := Iff.rfl

/-- Feasibility projection from `IsCcgMasterOpt`. -/
theorem IsCcgMasterOpt.feasible
    (h : IsCcgMasterOpt P BinDom Z Aeq beq Aineq bineq b c g₁ f₂ xEv w xDv yDv z yGv μ ν) :
    IsCcgMasterFeasible P BinDom Z Aeq beq Aineq bineq b c xEv w xDv yDv z yGv μ ν := h.1

/-- Objective inequality projection from `IsCcgMasterOpt`. -/
theorem IsCcgMasterOpt.le_of_feasible
    (h : IsCcgMasterOpt P BinDom Z Aeq beq Aineq bineq b c g₁ f₂ xEv w xDv yDv z yGv μ ν)
    (h' : IsCcgMasterFeasible P BinDom Z Aeq beq Aineq bineq b c xEv
      w' xDv' yDv' z' yGv' μ' ν') :
    ccgMasterObj g₁ f₂ xDv yDv z ≤ ccgMasterObj g₁ f₂ xDv' yDv' z' :=
  h.2 w' xDv' yDv' z' yGv' μ' ν' h'

/-- Valid lower-bound extension theorem for the high-point C&CG master problem: if
`(w, (x, y), z)` is reduced-bilevel feasible for the mixed-binary lower-level set `X s w`,
each enumerated `xEv s e ∈ BinDom`, and for every `s, e` the fixed-binary LP at `(w, xEv s e)`
attains a minimum `yG`, then `(w, x, y, z)` extends to an `IsCcgMasterFeasible` solution with
identical objective value. -/
theorem ccgMaster_valid_lowerBound_of_enumerated_feasible
    (g₁ : S → ((dB → ℝ) × (dC → ℝ)) → ℝ) (f₂ : S → W → ℝ)
    {x : S → dB → ℝ} {y : S → dC → ℝ}
    (hxEv : ∀ s e, xEv s e ∈ BinDom)
    (hRed : IsReducedBilevelFeasible P
      (fun s w' ↦ {v : (dB → ℝ) × (dC → ℝ) | v.1 ∈ BinDom ∧
        IsMixedLPFeasible (Aeq s) (beq s w' v.1) (Aineq s) (bineq s w' v.1) v.2})
      Z (fun s v ↦ b s ⬝ᵥ v.1 + c s ⬝ᵥ v.2) w (fun s ↦ (x s, y s)) z)
    (hAtt : ∀ s e, ∃ yG, IsMixedLPOpt (Aeq s) (beq s w (xEv s e))
      (Aineq s) (bineq s w (xEv s e)) (c s) yG) :
    ∃ yGv μ ν,
      IsCcgMasterFeasible P BinDom Z Aeq beq Aineq bineq b c xEv w x y z yGv μ ν ∧
        ccgMasterObj g₁ f₂ x y z = twoLevelBilevelObj g₁ f₂ (fun s ↦ (x s, y s)) z := by
  have hEx : ∀ s e, ∃ yG μ ν,
      IsMixedLPKKT (Aeq s) (beq s w (xEv s e)) (Aineq s) (bineq s w (xEv s e))
        (c s) yG μ ν ∧
      b s ⬝ᵥ x s + c s ⬝ᵥ y s ≤ b s ⬝ᵥ xEv s e + c s ⬝ᵥ yG := by
    intro s e
    obtain ⟨yG, hyG⟩ := hAtt s e
    obtain ⟨μ, ν, hKKT⟩ :=
      (isMixedLPOpt_iff_exists_isMixedLPKKT (Aeq s) (beq s w (xEv s e))
        (Aineq s) (bineq s w (xEv s e)) (c s) yG).mp hyG
    have hMem : (xEv s e, yG) ∈
        {v : (dB → ℝ) × (dC → ℝ) | v.1 ∈ BinDom ∧
          IsMixedLPFeasible (Aeq s) (beq s w v.1) (Aineq s) (bineq s w v.1) v.2} :=
      ⟨hxEv s e, hKKT.feasible⟩
    have hCut : b s ⬝ᵥ x s + c s ⬝ᵥ y s ≤ b s ⬝ᵥ xEv s e + c s ⬝ᵥ yG :=
      (hRed.isMinOn_firstStage s) hMem
    exact ⟨yG, μ, ν, hKKT, hCut⟩
  choose yGv μ ν hKKT hCut using hEx
  exact ⟨yGv, μ, ν, ⟨hRed.mem_upper, fun s ↦ hRed.mem_firstStage s,
    hRed.mem_secondStage, hKKT, hCut⟩, rfl⟩

/-- Any optimal solution of the high-point C&CG master problem bounds from below the objective
of every reduced-bilevel feasible point `(w, x, y, z)` satisfying fixed-binary LP attainment on
`xEv`. -/
theorem IsCcgMasterOpt.le_of_isReducedBilevelFeasible
    {wStar : U} {xStar : S → dB → ℝ} {yStar : S → dC → ℝ} {zStar : S → W}
    {yGStar : S → E → (dC → ℝ)} {μStar : S → E → (m₁ → ℝ)} {νStar : S → E → (m₂ → ℝ)}
    {x : S → dB → ℝ} {y : S → dC → ℝ}
    (hOpt : IsCcgMasterOpt P BinDom Z Aeq beq Aineq bineq b c g₁ f₂ xEv
      wStar xStar yStar zStar yGStar μStar νStar)
    (hxEv : ∀ s e, xEv s e ∈ BinDom)
    (hRed : IsReducedBilevelFeasible P
      (fun s w' ↦ {v : (dB → ℝ) × (dC → ℝ) | v.1 ∈ BinDom ∧
        IsMixedLPFeasible (Aeq s) (beq s w' v.1) (Aineq s) (bineq s w' v.1) v.2})
      Z (fun s v ↦ b s ⬝ᵥ v.1 + c s ⬝ᵥ v.2) w (fun s ↦ (x s, y s)) z)
    (hAtt : ∀ s e, ∃ yG, IsMixedLPOpt (Aeq s) (beq s w (xEv s e))
      (Aineq s) (bineq s w (xEv s e)) (c s) yG) :
    ccgMasterObj g₁ f₂ xStar yStar zStar ≤
      twoLevelBilevelObj g₁ f₂ (fun s ↦ (x s, y s)) z := by
  obtain ⟨yGv, μ, ν, hFeas, hEq⟩ :=
    ccgMaster_valid_lowerBound_of_enumerated_feasible g₁ f₂ hxEv hRed hAtt
  exact (hOpt.le_of_feasible hFeas).trans_eq hEq

/-- Any optimal solution of the high-point C&CG master problem bounds from below the objective of
every two-level bilevel feasible point `(w, x, y, z)` satisfying fixed-binary LP attainment on
`xEv`. -/
theorem IsCcgMasterOpt.le_of_isTwoLevelBilevelFeasible
    {wStar : U} {xStar : S → dB → ℝ} {yStar : S → dC → ℝ} {zStar : S → W}
    {yGStar : S → E → (dC → ℝ)} {μStar : S → E → (m₁ → ℝ)} {νStar : S → E → (m₂ → ℝ)}
    {x : S → dB → ℝ} {y : S → dC → ℝ}
    (hOpt : IsCcgMasterOpt P BinDom Z Aeq beq Aineq bineq b c g₁ f₂ xEv
      wStar xStar yStar zStar yGStar μStar νStar)
    (hxEv : ∀ s e, xEv s e ∈ BinDom)
    (hTwo : IsTwoLevelBilevelFeasible P
      (fun s w' ↦ {v : (dB → ℝ) × (dC → ℝ) | v.1 ∈ BinDom ∧
        IsMixedLPFeasible (Aeq s) (beq s w' v.1) (Aineq s) (bineq s w' v.1) v.2})
      Z (fun s v ↦ b s ⬝ᵥ v.1 + c s ⬝ᵥ v.2) f₂ w (fun s ↦ (x s, y s)) z)
    (hAtt : ∀ s e, ∃ yG, IsMixedLPOpt (Aeq s) (beq s w (xEv s e))
      (Aineq s) (bineq s w (xEv s e)) (c s) yG) :
    ccgMasterObj g₁ f₂ xStar yStar zStar ≤
      twoLevelBilevelObj g₁ f₂ (fun s ↦ (x s, y s)) z :=
  hOpt.le_of_isReducedBilevelFeasible hxEv hTwo.toReduced hAtt

end MasterOpt

section MasterComplete
variable {S E U W dB dC m₁ m₂ : Type*} [Fintype dB] [Fintype dC] [Fintype m₁] [Fintype m₂]

/-- Complete-enumeration soundness: when `xEv s` covers every binary point in `BinDom`, every
C&CG master feasible solution `(w, xDv, yDv, z)` is already reduced-bilevel feasible. -/
theorem isReducedBilevelFeasible_of_isCcgMasterFeasible_complete
    {P : Set U} {BinDom : Set (dB → ℝ)}
    {Z : S → U → ((dB → ℝ) × (dC → ℝ)) → Set W}
    {Aeq : S → Matrix m₁ dC ℝ} {beq : S → U → (dB → ℝ) → (m₁ → ℝ)}
    {Aineq : S → Matrix m₂ dC ℝ} {bineq : S → U → (dB → ℝ) → (m₂ → ℝ)}
    {b : S → dB → ℝ} {c : S → dC → ℝ} {xEv : S → E → (dB → ℝ)}
    {w : U} {xDv : S → dB → ℝ} {yDv : S → dC → ℝ} {z : S → W}
    {yGv : S → E → (dC → ℝ)} {μ : S → E → (m₁ → ℝ)} {ν : S → E → (m₂ → ℝ)}
    (hEnum : ∀ s (x' : dB → ℝ), x' ∈ BinDom → ∃ e : E, xEv s e = x')
    (hMaster : IsCcgMasterFeasible P BinDom Z Aeq beq Aineq bineq b c xEv
      w xDv yDv z yGv μ ν) :
    IsReducedBilevelFeasible P
      (fun s w' ↦ {v : (dB → ℝ) × (dC → ℝ) | v.1 ∈ BinDom ∧
        IsMixedLPFeasible (Aeq s) (beq s w' v.1) (Aineq s) (bineq s w' v.1) v.2})
      Z (fun s v ↦ b s ⬝ᵥ v.1 + c s ⬝ᵥ v.2) w (fun s ↦ (xDv s, yDv s)) z := by
  refine ⟨hMaster.mem_upper, fun s ↦ ⟨⟨hMaster.mem_binDom s, hMaster.mixedLPFeasible s⟩, ?_⟩,
    hMaster.mem_secondStage⟩
  rintro ⟨x', y'⟩ ⟨hx', hy'⟩
  obtain ⟨e, he⟩ := hEnum s x' hx'
  have hKKT := hMaster.isMixedLPKKT s e
  rw [he] at hKKT
  have hLPOpt : IsMixedLPOpt (Aeq s) (beq s w x') (Aineq s) (bineq s w x') (c s) (yGv s e) :=
    (isMixedLPOpt_iff_exists_isMixedLPKKT _ _ _ _ _ _).mpr ⟨μ s e, ν s e, hKKT⟩
  have hCut := hMaster.objCut s e
  rw [he] at hCut
  have hOptLe : c s ⬝ᵥ yGv s e ≤ c s ⬝ᵥ y' := hLPOpt.le_of_feasible hy'
  change b s ⬝ᵥ xDv s + c s ⬝ᵥ yDv s ≤ b s ⬝ᵥ x' + c s ⬝ᵥ y'
  linarith

end MasterComplete

section GapTermination

/-- $\varepsilon$-optimality termination certificate for C&CG: when `0 < UB`, `LB ≤ opt ≤ UB`,
and `(UB - LB) / UB ≤ ε`, the incumbent relative optimality gap
`Optimization.relativeOptimalityGap UB opt` lies in `[0, ε]` and satisfies `(1 - ε) * UB ≤ opt`
and `UB - opt ≤ ε * UB`, via `PaperLib.Optimization.eps_optimal_of_relativeOptimalityGap_le`. -/
theorem ccg_eps_optimal_of_gap_le {LB opt UB ε : ℝ}
    (hUB : 0 < UB) (hLB : LB ≤ opt) (hOpt : opt ≤ UB) (hGap : (UB - LB) / UB ≤ ε) :
    0 ≤ Optimization.relativeOptimalityGap UB opt ∧
      Optimization.relativeOptimalityGap UB opt ≤ ε ∧
      (1 - ε) * UB ≤ opt ∧ UB - opt ≤ ε * UB := by
  have hGap' : Optimization.relativeOptimalityGap UB LB ≤ ε := by
    rwa [Optimization.relativeOptimalityGap_apply]
  obtain ⟨h1, h2, _⟩ :=
    PaperLib.Optimization.eps_optimal_of_relativeOptimalityGap_le hUB hLB hOpt hGap'
  refine ⟨Optimization.relativeOptimalityGap_nonneg hUB hOpt, ?_, h1, h2⟩
  rw [Optimization.relativeOptimalityGap_apply]
  exact (div_le_iff₀ hUB).mpr h2

end GapTermination

end CcgMaster

/-! ### Part 5: Witnesses (under standard Lean axioms) & Sharpness Counterexamples -/

section Witnesses

private def witnessAeq : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1

private def witnessAineq : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then -1 else 0

/-- Positive witness on `ℝ` with `Fin 2` scenarios verifying `IsReducedBilevelOpt →
IsTwoLevelBilevelOpt`, `IsSP2Opt`, `IsMixedLPKKT`, and `IsComplementarityBigM`. -/
theorem exists_optimisticCcg_positive_witness_fin2 :
    (∃ (P : Set ℝ) (X : Fin 2 → ℝ → Set ℝ) (Z : Fin 2 → ℝ → ℝ → Set ℝ)
      (f₁ g₁ : Fin 2 → ℝ → ℝ) (f₂ : Fin 2 → ℝ → ℝ)
      (w : ℝ) (v z : Fin 2 → ℝ),
      IsReducedBilevelOpt P X Z f₁ g₁ f₂ w v z ∧
        IsTwoLevelBilevelOpt P X Z f₁ g₁ f₂ w v z ∧
        IsSP1Opt (X 1 w) (f₁ 1) (f₁ 1 (v 1)) (v 1) ∧
        IsSP2Opt (X 1 w) (Z 1 w) (f₁ 1) (g₁ 1) (f₂ 1) (f₁ 1 (v 1)) (v 1) (z 1)) ∧
    (∃ (Aeq : Matrix (Fin 1) (Fin 2) ℝ) (beq : Fin 1 → ℝ)
      (Aineq : Matrix (Fin 2) (Fin 2) ℝ) (bineq c y ν : Fin 2 → ℝ)
      (μEq : Fin 1 → ℝ) (β : Fin 2 → ℝ),
      IsMixedLPKKT Aeq beq Aineq bineq c y μEq ν ∧
        (∀ i, IsComplementarityBigM 5 5 (ν i) (bineq i - (Aineq *ᵥ y) i) (β i)) ∧
        β 0 = 0 ∧ β 1 = 1) := by
  let P : Set ℝ := Set.Icc 0 1
  let X : Fin 2 → ℝ → Set ℝ := fun s w ↦ Set.Icc (w + (s : ℝ)) (w + (s : ℝ) + 2)
  let Z : Fin 2 → ℝ → ℝ → Set ℝ := fun _ w v ↦ Set.Icc (v - w) (v - w + 2)
  let f₁ : Fin 2 → ℝ → ℝ := fun _ v ↦ v
  let g₁ : Fin 2 → ℝ → ℝ := fun _ v ↦ v
  let f₂ : Fin 2 → ℝ → ℝ := fun _ z ↦ z
  let w : ℝ := 0
  let v : Fin 2 → ℝ := fun s ↦ (s : ℝ)
  let z : Fin 2 → ℝ := fun s ↦ (s : ℝ)
  have hRedFeas : IsReducedBilevelFeasible P X Z f₁ w v z := by
    refine ⟨⟨le_rfl, by norm_num⟩, fun s ↦ ⟨⟨?_, ?_⟩, fun x hx ↦ ?_⟩, fun s ↦ ⟨?_, ?_⟩⟩
    · simp [w, v]
    · simp [w, v]
    · simp only [X, Set.mem_Icc, w] at hx
      dsimp [f₁, v]
      linarith [hx.1]
    · simp [w, v, z]
    · simp [w, v, z]
  have hRedOpt : IsReducedBilevelOpt P X Z f₁ g₁ f₂ w v z := by
    refine ⟨hRedFeas, fun w' v' z' h' ↦ ?_⟩
    rw [twoLevelBilevelObj_apply, twoLevelBilevelObj_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by norm_num)
    have hw' : 0 ≤ w' := (h'.mem_upper).1
    have hv' : w' + (s : ℝ) ≤ v' s := (h'.mem_firstStage s).1
    have hz' : v' s - w' ≤ z' s := (h'.mem_secondStage s).1
    dsimp [g₁, f₂, v, z]
    linarith
  have hTwoOpt : IsTwoLevelBilevelOpt P X Z f₁ g₁ f₂ w v z := hRedOpt.isTwoLevelBilevelOpt
  have hSP1 : IsSP1Opt (X 1 w) (f₁ 1) (f₁ 1 (v 1)) (v 1) :=
    ⟨hRedFeas.mem_firstStage 1, hRedFeas.isMinOn_firstStage 1, rfl⟩
  have hSP2 : IsSP2Opt (X 1 w) (Z 1 w) (f₁ 1) (g₁ 1) (f₂ 1) (f₁ 1 (v 1)) (v 1) (z 1) := by
    refine ⟨⟨hRedFeas.mem_firstStage 1, le_rfl, hRedFeas.mem_secondStage 1⟩, fun v' z' hvz' ↦ ?_⟩
    have hv' : (1 : ℝ) ≤ v' := by simpa [X, w] using (hvz'.mem_first).1
    have hz' : v' ≤ z' := by simpa [Z, w] using (hvz'.mem_second).1
    dsimp [g₁, f₂, v, z]
    simp only [Nat.cast_one]
    linarith
  refine ⟨⟨P, X, Z, f₁, g₁, f₂, w, v, z, hRedOpt, hTwoOpt, hSP1, hSP2⟩, ?_⟩
  let beq : Fin 1 → ℝ := fun _ ↦ 3
  let bineq : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 0
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 0
  let μEq : Fin 1 → ℝ := fun _ ↦ -1
  let ν : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let β : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hKKT : IsMixedLPKKT witnessAeq beq witnessAineq bineq c y μEq ν := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · ext i; fin_cases i
      simp [witnessAeq, beq, y, mulVec, dotProduct]
    · intro i; fin_cases i <;>
        simp [witnessAineq, bineq, y, mulVec, dotProduct]
    · intro i; fin_cases i <;> simp [ν]
    · intro i; fin_cases i <;>
        simp [witnessAineq, bineq, y, ν, mulVec, dotProduct]
    · ext j; fin_cases j
      · simp [c, witnessAeq, witnessAineq, μEq, ν, mulVec, dotProduct, Fin.sum_univ_two]
      · norm_num [c, witnessAeq, witnessAineq, μEq, ν, mulVec, dotProduct, Fin.sum_univ_two,
          Function.swap]
  refine ⟨witnessAeq, beq, witnessAineq, bineq, c, y, ν, μEq, β, hKKT, fun i ↦ ?_, rfl, rfl⟩
  fin_cases i
  · simp [isComplementarityBigM_iff, ν, β, bineq, witnessAineq, y, mulVec, dotProduct]
    norm_num
  · simp [isComplementarityBigM_iff, ν, β, bineq, witnessAineq, y, mulVec, dotProduct]

/-- Sharpness counterexample 1: flipping the upper-level weight on the second stage from `+f₂` to
`-f₂` produces a reduced-bilevel optimal solution on `Fin 2` scenarios that fails to be
two-level feasible. -/
theorem exists_neg_secondStage_counterexample_fin2 :
    ∃ (P : Set Unit) (X : Fin 2 → Unit → Set Unit) (Z : Fin 2 → Unit → Unit → Set ℝ)
      (f₁ g₁ : Fin 2 → Unit → ℝ) (f₂ : Fin 2 → ℝ → ℝ)
      (w : Unit) (v : Fin 2 → Unit) (z : Fin 2 → ℝ),
      IsReducedBilevelOpt P X Z f₁ g₁ (fun s z' ↦ -f₂ s z') w v z ∧
        ¬ IsTwoLevelBilevelFeasible P X Z f₁ f₂ w v z := by
  let P : Set Unit := Set.univ
  let X : Fin 2 → Unit → Set Unit := fun _ _ ↦ Set.univ
  let Z : Fin 2 → Unit → Unit → Set ℝ := fun _ _ _ ↦ Set.Icc 0 1
  let f₁ : Fin 2 → Unit → ℝ := fun _ _ ↦ 0
  let g₁ : Fin 2 → Unit → ℝ := fun _ _ ↦ 0
  let f₂ : Fin 2 → ℝ → ℝ := fun _ z' ↦ z'
  refine ⟨P, X, Z, f₁, g₁, f₂, (), fun _ ↦ (), fun _ ↦ 1, ⟨?_, ?_⟩, fun hTwo ↦ ?_⟩
  · exact ⟨Set.mem_univ _, fun _ ↦ ⟨Set.mem_univ _, fun _ _ ↦ le_rfl⟩,
      fun _ ↦ ⟨by norm_num, le_rfl⟩⟩
  · intro _ _ z' h'
    rw [twoLevelBilevelObj_apply, twoLevelBilevelObj_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by norm_num)
    have hz' : z' s ≤ 1 := (h'.mem_secondStage s).2
    dsimp [g₁, f₂]
    linarith
  · have hMin := hTwo.isMinOn_secondStage 0 (by simp [Z] : (0 : ℝ) ∈ Z 0 () ())
    dsimp [f₂] at hMin
    norm_num at hMin

/-- Sharpness counterexample 2: an insufficient Big-$M$ bound (`M₁ < ν`) rejects a valid
complementarity pair `(ν, s) = (2, 0)` for every `β : ℝ`. -/
theorem exists_insufficient_bigM_counterexample :
    ∃ (M₁ M₂ ν s : ℝ), 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ ν ∧ 0 ≤ s ∧ ν * s = 0 ∧
      ∀ β : ℝ, ¬ IsComplementarityBigM M₁ M₂ ν s β := by
  refine ⟨1, 1, 2, 0, by norm_num, by norm_num, by norm_num, by norm_num, mul_zero 2, fun β h ↦ ?_⟩
  rcases h.isBinary with rfl | rfl
  · have hLe := h.le_left; norm_num at hLe
  · have hLe := h.le_right; norm_num at hLe
    linarith [h.le_left]

/-- Sharpness counterexample 3: an enumerated binary decision `xEv` that is valid in `BinDom` can
cause `IsCcgMasterFeasible` to reject a reduced-bilevel optimal point `(w = 1, x = 0, y = 0, z = 1)`
whose optimal `w` makes `xEv` continuous-infeasible. -/
theorem exists_infeasible_enum_ccgMaster_counterexample :
    ∃ (P : Set ℝ) (BinDom : Set (Fin 1 → ℝ))
      (Z : Unit → ℝ → ((Fin 1 → ℝ) × (Fin 1 → ℝ)) → Set ℝ)
      (Aeq : Unit → Matrix (Fin 0) (Fin 1) ℝ)
      (beq : Unit → ℝ → (Fin 1 → ℝ) → (Fin 0 → ℝ))
      (Aineq : Unit → Matrix (Fin 2) (Fin 1) ℝ)
      (bineq : Unit → ℝ → (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (b c : Unit → Fin 1 → ℝ)
      (g₁ : Unit → ((Fin 1 → ℝ) × (Fin 1 → ℝ)) → ℝ)
      (f₂ : Unit → ℝ → ℝ)
      (xEv : Unit → Unit → (Fin 1 → ℝ))
      (w : ℝ) (x : Unit → Fin 1 → ℝ) (y : Unit → Fin 1 → ℝ) (z : Unit → ℝ),
      (∀ s e, xEv s e ∈ BinDom) ∧
      IsReducedBilevelOpt P
        (fun s w' ↦ {v : (Fin 1 → ℝ) × (Fin 1 → ℝ) | v.1 ∈ BinDom ∧
          IsMixedLPFeasible (Aeq s) (beq s w' v.1) (Aineq s) (bineq s w' v.1) v.2})
        Z (fun s v ↦ b s ⬝ᵥ v.1 + c s ⬝ᵥ v.2) g₁ f₂ w (fun s ↦ (x s, y s)) z ∧
      (∀ xDv yDv yGv μ ν,
        ¬ IsCcgMasterFeasible P BinDom Z Aeq beq Aineq bineq b c xEv
          w xDv yDv z yGv μ ν) := by
  let P : Set ℝ := Set.Icc 0 1
  let BinDom : Set (Fin 1 → ℝ) := {x | Optimization.IsBinaryVec x}
  let Z : Unit → ℝ → ((Fin 1 → ℝ) × (Fin 1 → ℝ)) → Set ℝ := fun _ w' _ ↦ {w'}
  let Aeq : Unit → Matrix (Fin 0) (Fin 1) ℝ := fun _ ↦ Matrix.of fun i _ ↦ Fin.elim0 i
  let beq : Unit → ℝ → (Fin 1 → ℝ) → (Fin 0 → ℝ) := fun _ _ _ i ↦ Fin.elim0 i
  let Aineq : Unit → Matrix (Fin 2) (Fin 1) ℝ :=
    fun _ ↦ Matrix.of fun i _ ↦ if i = 0 then 1 else -1
  let bineq : Unit → ℝ → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
    fun _ w' x' i ↦ if i = 0 then 1 - w' - x' 0 else 0
  let b : Unit → Fin 1 → ℝ := fun _ _ ↦ 0
  let c : Unit → Fin 1 → ℝ := fun _ _ ↦ 1
  let g₁ : Unit → ((Fin 1 → ℝ) × (Fin 1 → ℝ)) → ℝ := fun _ _ ↦ 0
  let f₂ : Unit → ℝ → ℝ := fun _ z' ↦ -z'
  let xEv : Unit → Unit → (Fin 1 → ℝ) := fun _ _ _ ↦ 1
  let w : ℝ := 1
  let x : Unit → Fin 1 → ℝ := fun _ _ ↦ 0
  let y : Unit → Fin 1 → ℝ := fun _ _ ↦ 0
  let z : Unit → ℝ := fun _ ↦ 1
  have hxEv : ∀ s e, xEv s e ∈ BinDom := fun _ _ _ ↦ Optimization.isBinary_one
  have hRedFeas : IsReducedBilevelFeasible P
      (fun s w' ↦ {v : (Fin 1 → ℝ) × (Fin 1 → ℝ) | v.1 ∈ BinDom ∧
        IsMixedLPFeasible (Aeq s) (beq s w' v.1) (Aineq s) (bineq s w' v.1) v.2})
      Z (fun s v ↦ b s ⬝ᵥ v.1 + c s ⬝ᵥ v.2) w (fun s ↦ (x s, y s)) z := by
    refine ⟨⟨by norm_num, le_rfl⟩, fun () ↦ ⟨⟨fun _ ↦ Optimization.isBinary_zero, ?_, ?_⟩, ?_⟩,
      fun () ↦ rfl⟩
    · ext i; exact Fin.elim0 i
    · intro i; fin_cases i <;> simp [Aineq, bineq, w, x, y, mulVec, dotProduct]
    · rintro ⟨x', y'⟩ ⟨hx', _, hyIneq⟩
      have h0 : y' 0 ≤ 1 - w - x' 0 := by
        simpa [Aineq, bineq, mulVec, dotProduct] using hyIneq 0
      have h1 : -y' 0 ≤ 0 := by
        simpa [Aineq, bineq, mulVec, dotProduct] using hyIneq 1
      have hx0 : x' 0 = 0 := by
        rcases hx' 0 with hZero | hOne
        · exact hZero
        · have hOne' : x' 0 = 1 := hOne
          dsimp only [w] at h0
          linarith
      have hy0 : y' 0 = 0 := by
        dsimp only [w] at h0
        linarith
      simp [b, c, dotProduct, x, y, hy0]
  have hRedOpt : IsReducedBilevelOpt P
      (fun s w' ↦ {v : (Fin 1 → ℝ) × (Fin 1 → ℝ) | v.1 ∈ BinDom ∧
        IsMixedLPFeasible (Aeq s) (beq s w' v.1) (Aineq s) (bineq s w' v.1) v.2})
      Z (fun s v ↦ b s ⬝ᵥ v.1 + c s ⬝ᵥ v.2) g₁ f₂ w (fun s ↦ (x s, y s)) z := by
    refine ⟨hRedFeas, fun w' v' z' h' ↦ ?_⟩
    rw [twoLevelBilevelObj_apply, twoLevelBilevelObj_apply]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hw' : w' ≤ 1 := (h'.mem_upper).2
    have hz' : z' () = w' := h'.mem_secondStage ()
    simpa [g₁, f₂, z, hz'] using hw'
  refine ⟨P, BinDom, Z, Aeq, beq, Aineq, bineq, b, c, g₁, f₂, xEv, w, x, y, z,
    hxEv, hRedOpt, fun _ _ yGv _ _ hM ↦ ?_⟩
  have hLP := (hM.isMixedLPKKT () ()).feasible.ineq
  have h0 := hLP 0
  have h1 := hLP 1
  simp [Aineq, bineq, mulVec, dotProduct, w, xEv] at h0 h1
  linarith

end Witnesses

end Optimization.Bilevel
