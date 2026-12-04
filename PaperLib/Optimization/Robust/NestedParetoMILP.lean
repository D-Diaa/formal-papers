/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Robust.NestedRobustMILP

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mixed-Integer Linear Reformulation for Nested Pareto Assortment Experimentation

This module establishes the mixed-integer linear optimization (MILP) reformulation of the Pareto
assortment experimentation problem `(RO-Pareto)`:
`max_{S ∈ assortmentsContaining i0} {bestCaseAssortmentRevenue S | theta ≤ worstCase S}`
under nested past assortments, for both general tolerance `eta ≥ 0` (`.l1` and `.lInf`) and
simplified zero-tolerance (`η = 0`), with feasibility threshold `theta ≤ maxRobustAssortmentValue`.

## Main declarations

* `Optimization.paretoFeasibleSet`, `Optimization.paretoBestCaseValue`: Pareto feasible
  assortments `{S ∈ assortments | theta ≤ worstCaseAssortmentRevenue S}` and best-case supremum.
* `Optimization.IsNestedLinearBlockedBounds`, `Optimization.IsNestedParetoMILPFeasible`,
  `Optimization.IsNestedParetoZeroMILPFeasible`: linearized big-M blocked-vertex bounds and
  Pareto MILP feasibility predicates for general `eta ≥ 0` and simplified `η = 0`.
* `Optimization.exists_isNestedParetoMILPFeasible_iff`: exact feasibility threshold
  `theta ≤ maxRobustAssortmentValue`.
* `Optimization.exists_isNestedParetoMILPFeasible_eq_paretoBestCaseValue`,
  `Optimization.paretoBestCaseValue_eq_sSup_nestedParetoMILP`,
  `Optimization.exists_isNestedParetoZeroMILPFeasible_eq_paretoBestCaseValue`,
  `Optimization.paretoBestCaseValue_zero_eq_sSup_nestedParetoZeroMILP`: attainment and `sSup`
  equivalence for general `eta ≥ 0` and simplified `η = 0`.
* `Optimization.nestedParetoMILP_fin2_witness`: non-degenerate `Fin 2` positive and negative
  witness.

## Verification

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators Matrix

namespace Optimization

open ProbabilityTheory

/-! ### 1. Pareto Feasible Assortments and MILP Feasibility -/

section ParetoMILP

variable {α : Type*} {M : ℕ}

/-- Subset of candidate `assortments` whose worst-case expected revenue meets threshold `theta`. -/
@[expose]
noncomputable def paretoFeasibleSet [Fintype α] [LinearOrder α] (r : α → ℝ)
    (past : Fin M → Finset α)
    (v : Fin M → α → ℝ) (normKind : ErrNormKind) (eta theta : ℝ)
    (assortments : Finset (Finset α)) : Finset (Finset α) :=
  @Finset.filter _ (fun S ↦ theta ≤ worstCaseAssortmentRevenue r past v normKind eta S)
    (Classical.decPred _) assortments

/-- Definitional unfolding of `Optimization.paretoFeasibleSet`. -/
theorem paretoFeasibleSet_def [Fintype α] [LinearOrder α] (r : α → ℝ)
    (past : Fin M → Finset α)
    (v : Fin M → α → ℝ) (normKind : ErrNormKind) (eta theta : ℝ)
    (assortments : Finset (Finset α)) :
    paretoFeasibleSet r past v normKind eta theta assortments =
      @Finset.filter _ (fun S ↦ theta ≤ worstCaseAssortmentRevenue r past v normKind eta S)
        (Classical.decPred _) assortments :=
  rfl

/-- Membership characterization for `Optimization.paretoFeasibleSet`. -/
@[simp, grind =]
theorem mem_paretoFeasibleSet [Fintype α] [LinearOrder α] {r : α → ℝ}
    {past : Fin M → Finset α}
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta theta : ℝ}
    {assortments : Finset (Finset α)} {S : Finset α} :
    S ∈ paretoFeasibleSet r past v normKind eta theta assortments ↔
      S ∈ assortments ∧ theta ≤ worstCaseAssortmentRevenue r past v normKind eta S := by
  classical
  simp [paretoFeasibleSet_def]

/-- Optimal best-case objective value over `paretoFeasibleSet`, returning `0` when empty. -/
@[expose]
noncomputable def paretoBestCaseValue [Fintype α] [LinearOrder α] (r : α → ℝ)
    (past : Fin M → Finset α)
    (v : Fin M → α → ℝ) (normKind : ErrNormKind) (eta theta : ℝ)
    (assortments : Finset (Finset α)) : ℝ :=
  @dite ℝ (paretoFeasibleSet r past v normKind eta theta assortments).Nonempty
    (Classical.propDecidable _)
    (fun h ↦ (paretoFeasibleSet r past v normKind eta theta assortments).sup' h
      fun S ↦ bestCaseAssortmentRevenue r past v normKind eta S)
    (fun _ ↦ 0)

/-- Definitional unfolding of `Optimization.paretoBestCaseValue`. -/
theorem paretoBestCaseValue_def [Fintype α] [LinearOrder α] (r : α → ℝ)
    (past : Fin M → Finset α)
    (v : Fin M → α → ℝ) (normKind : ErrNormKind) (eta theta : ℝ)
    (assortments : Finset (Finset α)) :
    paretoBestCaseValue r past v normKind eta theta assortments =
      @dite ℝ (paretoFeasibleSet r past v normKind eta theta assortments).Nonempty
        (Classical.propDecidable _)
        (fun h ↦ (paretoFeasibleSet r past v normKind eta theta assortments).sup' h
          fun S ↦ bestCaseAssortmentRevenue r past v normKind eta S)
        (fun _ ↦ 0) :=
  rfl

/-- Characterization of nonemptiness of `paretoFeasibleSet` as
`theta ≤ maxRobustAssortmentValue`. -/
theorem paretoFeasibleSet_nonempty_iff [Fintype α] [LinearOrder α] {r : α → ℝ}
    {past : Fin M → Finset α}
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta theta : ℝ}
    {assortments : Finset (Finset α)} (hass : assortments.Nonempty) :
    (paretoFeasibleSet r past v normKind eta theta assortments).Nonempty ↔
      theta ≤ maxRobustAssortmentValue r past v normKind eta assortments := by
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨hS_mem, hle⟩ := mem_paretoFeasibleSet.mp hS
    exact hle.trans (worstCaseAssortmentRevenue_le_maxRobustAssortmentValue r past v normKind eta
      hS_mem)
  · intro hle
    obtain ⟨S, hS_mem, hS_eq⟩ :=
      exists_mem_eq_maxRobustAssortmentValue r past v normKind eta hass
    exact ⟨S, mem_paretoFeasibleSet.mpr ⟨hS_mem, hle.trans_eq hS_eq.symm⟩⟩

/-- Linearized upper bounds forcing `g v.1 v.2 = 0` on `nestedRevenueBlockedVertices r past S`
for `x = assortmentIndicator S`. -/
@[expose]
def IsNestedLinearBlockedBounds [DecidableEq α] (r : α → ℝ) (past : Fin M → Finset α)
    (x : α → ℝ) (g : Fin M → α × ℝ → ℝ) : Prop :=
  (∀ v ∈ nestedRevenueStateVertices r past,
    v.2.1 ∈ freshAssortmentBlock past v.1 → v.2.2 ≠ r v.2.1 →
      g v.1 v.2 ≤ 1 - x v.2.1) ∧
  (∀ v ∈ nestedRevenueStateVertices r past,
    v.2.1 ∉ freshAssortmentBlock past v.1 →
    v.2.2 ∈ (freshAssortmentBlock past v.1).image r →
      g v.1 v.2 ≤ 1 - x v.2.1) ∧
  (∀ v ∈ nestedRevenueStateVertices r past,
    ∀ j ∈ freshAssortmentBlock past v.1, v.2.2 = r j →
      g v.1 v.2 ≤ x j)

/-- Definitional unfolding of `Optimization.IsNestedLinearBlockedBounds`. -/
theorem isNestedLinearBlockedBounds_def [DecidableEq α] (r : α → ℝ) (past : Fin M → Finset α)
    (x : α → ℝ) (g : Fin M → α × ℝ → ℝ) :
    IsNestedLinearBlockedBounds r past x g =
      ((∀ v ∈ nestedRevenueStateVertices r past,
        v.2.1 ∈ freshAssortmentBlock past v.1 → v.2.2 ≠ r v.2.1 →
          g v.1 v.2 ≤ 1 - x v.2.1) ∧
      (∀ v ∈ nestedRevenueStateVertices r past,
        v.2.1 ∉ freshAssortmentBlock past v.1 →
        v.2.2 ∈ (freshAssortmentBlock past v.1).image r →
          g v.1 v.2 ≤ 1 - x v.2.1) ∧
      (∀ v ∈ nestedRevenueStateVertices r past,
        ∀ j ∈ freshAssortmentBlock past v.1, v.2.2 = r j →
          g v.1 v.2 ≤ x j)) :=
  rfl

/-- Logical equivalence unfolding `Optimization.IsNestedLinearBlockedBounds`. -/
@[simp, grind =]
theorem isNestedLinearBlockedBounds_iff [DecidableEq α] {r : α → ℝ} {past : Fin M → Finset α}
    {x : α → ℝ} {g : Fin M → α × ℝ → ℝ} :
    IsNestedLinearBlockedBounds r past x g ↔
      (∀ v ∈ nestedRevenueStateVertices r past,
        v.2.1 ∈ freshAssortmentBlock past v.1 → v.2.2 ≠ r v.2.1 →
          g v.1 v.2 ≤ 1 - x v.2.1) ∧
      (∀ v ∈ nestedRevenueStateVertices r past,
        v.2.1 ∉ freshAssortmentBlock past v.1 →
        v.2.2 ∈ (freshAssortmentBlock past v.1).image r →
          g v.1 v.2 ≤ 1 - x v.2.1) ∧
      (∀ v ∈ nestedRevenueStateVertices r past,
        ∀ j ∈ freshAssortmentBlock past v.1, v.2.2 = r j →
          g v.1 v.2 ≤ x j) :=
  Iff.rfl

/-- Feasibility predicate for the big-M MILP reformulation of `(RO-Pareto)` under general error
norm `normKind` and tolerance `eta ≥ 0`. -/
@[expose]
def IsNestedParetoMILPFeasible [DecidableEq α] (r : α → ℝ) (past : Fin M → Finset α) [NeZero M]
    (i0 : α) (v : Fin M → α → ℝ) (normKind : ErrNormKind) (eta theta rMax : ℝ)
    (x : α → ℝ) (g : Fin M → α × ℝ → ℝ) (f : Fin M → α × ℝ → α × ℝ → ℝ) (eps : Fin M → α → ℝ)
    (αv : Fin M → α → ℝ) (β γ : Fin M × α × ℝ → ℝ) (μ z : ℝ) (ζ : Fin M → α → ℝ) : Prop :=
  IsBinaryVec x ∧ x i0 = 1 ∧
    IsNestedRelaxedFlowFeasible r past v normKind eta g f eps ∧
    IsNestedLinearBlockedBounds r past x g ∧
    IsPenalizedFlowDualFeasible r past normKind (nestedBigMPenalty r past rMax x)
      αv β γ μ z ζ ∧
    theta ≤ penalizedFlowDualObj past v normKind eta αv μ z ζ

/-- Definitional unfolding of `Optimization.IsNestedParetoMILPFeasible`. -/
theorem isNestedParetoMILPFeasible_def [DecidableEq α] (r : α → ℝ) (past : Fin M →
    Finset α) [NeZero M]
    (i0 : α) (v : Fin M → α → ℝ) (normKind : ErrNormKind) (eta theta rMax : ℝ)
    (x : α → ℝ) (g : Fin M → α × ℝ → ℝ) (f : Fin M → α × ℝ → α × ℝ → ℝ) (eps : Fin M → α → ℝ)
    (αv : Fin M → α → ℝ) (β γ : Fin M × α × ℝ → ℝ) (μ z : ℝ) (ζ : Fin M → α → ℝ) :
    IsNestedParetoMILPFeasible r past i0 v normKind eta theta rMax x g f eps αv β γ μ z ζ =
      (IsBinaryVec x ∧ x i0 = 1 ∧
        IsNestedRelaxedFlowFeasible r past v normKind eta g f eps ∧
        IsNestedLinearBlockedBounds r past x g ∧
        IsPenalizedFlowDualFeasible r past normKind (nestedBigMPenalty r past rMax x)
          αv β γ μ z ζ ∧
        theta ≤ penalizedFlowDualObj past v normKind eta αv μ z ζ) :=
  rfl

/-- Logical equivalence unfolding `Optimization.IsNestedParetoMILPFeasible`. -/
@[simp, grind =]
theorem isNestedParetoMILPFeasible_iff [DecidableEq α] {r : α → ℝ} {past : Fin M →
    Finset α} [NeZero M]
    {i0 : α} {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta theta rMax : ℝ}
    {x : α → ℝ} {g : Fin M → α × ℝ → ℝ} {f : Fin M → α × ℝ → α × ℝ → ℝ} {eps : Fin M → α → ℝ}
    {αv : Fin M → α → ℝ} {β γ : Fin M × α × ℝ → ℝ} {μ z : ℝ} {ζ : Fin M → α → ℝ} :
    IsNestedParetoMILPFeasible r past i0 v normKind eta theta rMax x g f eps αv β γ μ z ζ ↔
      IsBinaryVec x ∧ x i0 = 1 ∧
        IsNestedRelaxedFlowFeasible r past v normKind eta g f eps ∧
        IsNestedLinearBlockedBounds r past x g ∧
        IsPenalizedFlowDualFeasible r past normKind (nestedBigMPenalty r past rMax x)
          αv β γ μ z ζ ∧
        theta ≤ penalizedFlowDualObj past v normKind eta αv μ z ζ :=
  Iff.rfl

/-- Simplified zero-tolerance (`η = 0`) feasibility predicate for the big-M MILP reformulation
of `(RO-Pareto)`. -/
@[expose]
def IsNestedParetoZeroMILPFeasible [DecidableEq α] (r : α → ℝ) (past : Fin M → Finset α) [NeZero M]
    (i0 : α) (v : Fin M → α → ℝ) (normKind : ErrNormKind) (theta rMax : ℝ)
    (x : α → ℝ) (g : Fin M → α × ℝ → ℝ) (f : Fin M → α × ℝ → α × ℝ → ℝ)
    (αv : Fin M → α → ℝ) (β γ : Fin M × α × ℝ → ℝ) : Prop :=
  IsBinaryVec x ∧ x i0 = 1 ∧
    IsNestedRelaxedFlowFeasible r past v normKind 0 g f 0 ∧
    IsNestedLinearBlockedBounds r past x g ∧
    IsPenalizedFlowDualZeroFeasible r past (nestedBigMPenalty r past rMax x) αv β γ ∧
    theta ≤ penalizedFlowDualZeroObj past v αv

/-- Definitional unfolding of `Optimization.IsNestedParetoZeroMILPFeasible`. -/
theorem isNestedParetoZeroMILPFeasible_def [DecidableEq α] (r : α → ℝ) (past : Fin M →
    Finset α) [NeZero M]
    (i0 : α) (v : Fin M → α → ℝ) (normKind : ErrNormKind) (theta rMax : ℝ)
    (x : α → ℝ) (g : Fin M → α × ℝ → ℝ) (f : Fin M → α × ℝ → α × ℝ → ℝ)
    (αv : Fin M → α → ℝ) (β γ : Fin M × α × ℝ → ℝ) :
    IsNestedParetoZeroMILPFeasible r past i0 v normKind theta rMax x g f αv β γ =
      (IsBinaryVec x ∧ x i0 = 1 ∧
        IsNestedRelaxedFlowFeasible r past v normKind 0 g f 0 ∧
        IsNestedLinearBlockedBounds r past x g ∧
        IsPenalizedFlowDualZeroFeasible r past (nestedBigMPenalty r past rMax x) αv β γ ∧
        theta ≤ penalizedFlowDualZeroObj past v αv) :=
  rfl

/-- Logical equivalence unfolding `Optimization.IsNestedParetoZeroMILPFeasible`. -/
@[simp, grind =]
theorem isNestedParetoZeroMILPFeasible_iff [DecidableEq α] {r : α → ℝ} {past : Fin M →
    Finset α} [NeZero M]
    {i0 : α} {v : Fin M → α → ℝ} {normKind : ErrNormKind} {theta rMax : ℝ}
    {x : α → ℝ} {g : Fin M → α × ℝ → ℝ} {f : Fin M → α × ℝ → α × ℝ → ℝ}
    {αv : Fin M → α → ℝ} {β γ : Fin M × α × ℝ → ℝ} :
    IsNestedParetoZeroMILPFeasible r past i0 v normKind theta rMax x g f αv β γ ↔
      IsBinaryVec x ∧ x i0 = 1 ∧
        IsNestedRelaxedFlowFeasible r past v normKind 0 g f 0 ∧
        IsNestedLinearBlockedBounds r past x g ∧
        IsPenalizedFlowDualZeroFeasible r past (nestedBigMPenalty r past rMax x) αv β γ ∧
        theta ≤ penalizedFlowDualZeroObj past v αv :=
  Iff.rfl

private theorem inter_past0_nonempty [Fintype α] [DecidableEq α] [NeZero M] {past : Fin M →
    Finset α} {i0 : α}
    (hpast0 : i0 ∈ past ⟨0, NeZero.pos M⟩) {S : Finset α} (hS : S ∈ assortmentsContaining i0) :
    (S ∩ past ⟨0, NeZero.pos M⟩).Nonempty :=
  ⟨i0, Finset.mem_inter.mpr ⟨mem_assortmentsContaining.mp hS, hpast0⟩⟩

/-- For a binary vector `x` with encoded assortment `S = indicatorToAssortment x`, the relaxed
flow `(g, f, eps)` plus `IsNestedLinearBlockedBounds r past x g` is equivalent to compact LP
feasibility `IsNestedCompactLPFeasible r past v normKind eta S g f eps`. -/
theorem isNestedRelaxedFlow_and_linearBounds_iff_compact [Fintype α] [LinearOrder α] {r : α → ℝ}
    {past : Fin M → Finset α} [NeZero M] {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    {x : α → ℝ} (hx_bin : IsBinaryVec x) {g : Fin M → α × ℝ → ℝ}
    {f : Fin M → α × ℝ → α × ℝ → ℝ} {eps : Fin M → α → ℝ} :
    (IsNestedRelaxedFlowFeasible r past v normKind eta g f eps ∧
        IsNestedLinearBlockedBounds r past x g) ↔
      IsNestedCompactLPFeasible r past v normKind eta (indicatorToAssortment x) g f eps := by
  rw [isNestedCompactLPFeasible_iff]
  refine and_congr_right fun hrel ↦ ?_
  have hg0 : ∀ m u, 0 ≤ g m u := (isNestedRelaxedFlowFeasible_iff.mp hrel).1
  have hg1 : ∀ m u, g m u ≤ 1 := g_le_one_of_isNestedRelaxedFlowFeasible hrel
  have hx_eq : x = assortmentIndicator (indicatorToAssortment x) :=
    (assortmentIndicator_indicatorToAssortment hx_bin).symm
  have hb := g_eq_zero_on_blocked_iff_linear_bounds (r := r) (past := past)
    (S := indicatorToAssortment x) hg0 hg1
  rw [← hx_eq] at hb
  exact hb.symm

private theorem worstCase_ge_of_penalizedDualFeasible [Fintype α] [LinearOrder α] {r : α → ℝ}
    (hr_inj : Function.Injective r) {rMax : ℝ} {past : Fin M → Finset α} [NeZero M]
    (hnest : IsNestedAssortmentFamily past)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty)
    {x : α → ℝ} (hx_bin : IsBinaryVec x)
    (hS1 : (indicatorToAssortment x ∩ past ⟨0, NeZero.pos M⟩).Nonempty)
    {αv : Fin M → α → ℝ} {β γ : Fin M × α × ℝ → ℝ} {μ z : ℝ} {ζ : Fin M → α → ℝ}
    (hd : IsPenalizedFlowDualFeasible r past normKind (nestedBigMPenalty r past rMax x)
      αv β γ μ z ζ) :
    penalizedFlowDualObj past v normKind eta αv μ z ζ ≤
      worstCaseAssortmentRevenue r past v normKind eta (indicatorToAssortment x) := by
  let S := indicatorToAssortment x
  rw [(assortmentIndicator_indicatorToAssortment hx_bin).symm] at hd
  let pen := nestedBigMPenalty r past rMax (assortmentIndicator S)
  have hpen_zero : ∀ y ∈ nestedRevenueStateVertices r past,
      y ∉ nestedRevenueBlockedVertices r past S → pen y = 0 := fun y hy hnb ↦
    nestedBigMPenalty_eq_zero_of_notMem_blocked hy hnb
  obtain ⟨g₀, f₀, eps₀, hg₀, heq₀⟩ :=
    exists_isNestedRelaxedFlowFeasible_penalized_eq_worstCaseAssortmentRevenue
      hr_inj hnest hpast_univ hU hS1 pen hpen_zero
  linarith [penalizedFlow_weak_duality hg₀ hd]

private theorem worstCase_zero_ge_of_penalizedDualZeroFeasible [Fintype α] [LinearOrder α]
    {r : α → ℝ} (hr_inj : Function.Injective r) {rMax : ℝ} {past : Fin M → Finset α} [NeZero M]
    (hnest : IsNestedAssortmentFamily past)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind}
    (hU : (rankingAmbiguitySet past v normKind 0).Nonempty)
    {x : α → ℝ} (hx_bin : IsBinaryVec x)
    (hS1 : (indicatorToAssortment x ∩ past ⟨0, NeZero.pos M⟩).Nonempty)
    {αv : Fin M → α → ℝ} {β γ : Fin M × α × ℝ → ℝ}
    (hd : IsPenalizedFlowDualZeroFeasible r past (nestedBigMPenalty r past rMax x) αv β γ) :
    penalizedFlowDualZeroObj past v αv ≤
      worstCaseAssortmentRevenue r past v normKind 0 (indicatorToAssortment x) := by
  let S := indicatorToAssortment x
  rw [(assortmentIndicator_indicatorToAssortment hx_bin).symm] at hd
  let pen := nestedBigMPenalty r past rMax (assortmentIndicator S)
  have hpen_zero : ∀ y ∈ nestedRevenueStateVertices r past,
      y ∉ nestedRevenueBlockedVertices r past S → pen y = 0 := fun y hy hnb ↦
    nestedBigMPenalty_eq_zero_of_notMem_blocked hy hnb
  obtain ⟨g₀, f₀, eps₀, hg₀, heq₀⟩ :=
    exists_isNestedRelaxedFlowFeasible_penalized_eq_worstCaseAssortmentRevenue
      hr_inj hnest hpast_univ hU hS1 pen hpen_zero
  linarith [penalizedFlowZero_weak_duality hg₀ hd]

/-- **Feasibility Threshold (`thm:nested_reform_pareto`)**: the Pareto MILP is feasible if and only
if `paretoFeasibleSet` is nonempty, i.e., `theta ≤ maxRobustAssortmentValue`. -/
theorem exists_isNestedParetoMILPFeasible_iff [Fintype α] [LinearOrder α] {r : α →
    ℝ} (hr_inj : Function.Injective r)
    (hr_nonneg : ∀ j, 0 ≤ r j) {rMax : ℝ} (hr_le : ∀ j, r j ≤ rMax)
    {past : Fin M → Finset α} [NeZero M] (hnest : IsNestedAssortmentFamily past)
    {i0 : α} (hpast0 : i0 ∈ past ⟨0, NeZero.pos M⟩)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta theta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) :
    (∃ x g f eps αv β γ μ z ζ,
        IsNestedParetoMILPFeasible r past i0 v normKind eta theta rMax x g f eps αv β γ μ z ζ) ↔
      (paretoFeasibleSet r past v normKind eta theta (assortmentsContaining i0)).Nonempty := by
  constructor
  · rintro ⟨x, _, _, _, αv, β, γ, μ, z, ζ, hx_bin, hx_i0, _, _, hd, htheta⟩
    let S := indicatorToAssortment x
    have hS : S ∈ assortmentsContaining i0 :=
      indicatorToAssortment_mem_assortmentsContaining_iff.mpr hx_i0
    have hwc : theta ≤ worstCaseAssortmentRevenue r past v normKind eta S :=
      htheta.trans (worstCase_ge_of_penalizedDualFeasible hr_inj hnest hpast_univ hU
        hx_bin (inter_past0_nonempty hpast0 hS) hd)
    exact ⟨S, mem_paretoFeasibleSet.mpr ⟨hS, hwc⟩⟩
  · rintro ⟨S, hS⟩
    obtain ⟨hS_mem, htheta⟩ := mem_paretoFeasibleSet.mp hS
    have hS1 := inter_past0_nonempty hpast0 hS_mem
    obtain ⟨g, f, eps, hcomp, _⟩ :=
      exists_isNestedCompactLPFeasible_eq_worstCaseAssortmentRevenue hr_inj hnest hpast_univ hU hS1
    obtain ⟨αv, β, γ, μ, z, ζ, hdual_feas, hdual_eq⟩ :=
      exists_isNestedRobustMILPFeasible_eq_worstCase hr_inj hr_nonneg hr_le hnest hpast0
        hpast_univ hU hS_mem
    obtain ⟨hx_bin, hx_i0, hd⟩ := hdual_feas
    have hlin : IsNestedRelaxedFlowFeasible r past v normKind eta g f eps ∧
        IsNestedLinearBlockedBounds r past (assortmentIndicator S) g := by
      have hcomp' : IsNestedCompactLPFeasible r past v normKind eta
          (indicatorToAssortment (assortmentIndicator S)) g f eps := by
        simpa [indicatorToAssortment_assortmentIndicator] using hcomp
      exact (isNestedRelaxedFlow_and_linearBounds_iff_compact hx_bin).mpr hcomp'
    exact ⟨assortmentIndicator S, g, f, eps, αv, β, γ, μ, z, ζ,
      hx_bin, hx_i0, hlin.1, hlin.2, hd, htheta.trans_eq hdual_eq.symm⟩

private theorem nestedCompactLPObj_le_bestCase_of_feasible [Fintype α] [LinearOrder α] {r : α → ℝ}
    (hr_inj : Function.Injective r) {past : Fin M → Finset α} [NeZero M]
    (hnest : IsNestedAssortmentFamily past)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) {S : Finset α}
    (hS1 : (S ∩ past ⟨0, NeZero.pos M⟩).Nonempty)
    {g : Fin M → α × ℝ → ℝ} {f : Fin M → α × ℝ → α × ℝ → ℝ} {eps : Fin M → α → ℝ}
    (hcomp : IsNestedCompactLPFeasible r past v normKind eta S g f eps) :
    nestedCompactLPObj r past g ≤ bestCaseAssortmentRevenue r past v normKind eta S := by
  have hbdd : BddAbove {val : ℝ | ∃ g' f' eps',
      IsNestedCompactLPFeasible r past v normKind eta S g' f' eps' ∧
        val = nestedCompactLPObj r past g'} := by
    refine ⟨∑ u ∈ nestedRevenueStateLayer r past
        ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩, |u.2|, ?_⟩
    rintro _ ⟨g₁, f₁, eps₁, hc₁, rfl⟩
    rw [nestedCompactLPObj_def]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have h1 := g_le_one_of_isNestedRelaxedFlowFeasible
      (isNestedCompactLPFeasible_iff.mp hc₁).1
      ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ u
    have h0 := (isNestedRelaxedFlowFeasible_iff.mp
      (isNestedCompactLPFeasible_iff.mp hc₁).1).1
      ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ u
    have ha : u.2 * g₁ ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ u ≤
        |u.2| * g₁ ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ u :=
      mul_le_mul_of_nonneg_right (le_abs_self u.2) h0
    have hb : |u.2| * g₁ ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ u ≤ |u.2| * 1 :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg u.2)
    linarith
  rw [bestCaseAssortmentRevenue_eq_sSup_nestedCompactLP hr_inj hnest hpast_univ hU hS1]
  exact le_csSup hbdd ⟨g, f, eps, hcomp, rfl⟩

/-- Upper bound: every `IsNestedParetoMILPFeasible` solution has `nestedCompactLPObj r past g` at
most `paretoBestCaseValue`. -/
theorem isNestedParetoMILPFeasible_le_paretoBestCaseValue [Fintype α] [LinearOrder α] {r : α → ℝ}
    (hr_inj : Function.Injective r) {rMax : ℝ}
    {past : Fin M → Finset α} [NeZero M]
    (hnest : IsNestedAssortmentFamily past) {i0 : α} (hpast0 : i0 ∈ past ⟨0, NeZero.pos M⟩)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta theta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty)
    {x : α → ℝ} {g : Fin M → α × ℝ → ℝ} {f : Fin M → α × ℝ → α × ℝ → ℝ} {eps : Fin M → α → ℝ}
    {αv : Fin M → α → ℝ} {β γ : Fin M × α × ℝ → ℝ} {μ z : ℝ} {ζ : Fin M → α → ℝ}
    (hfeas : IsNestedParetoMILPFeasible r past i0 v normKind eta theta rMax
      x g f eps αv β γ μ z ζ) :
    nestedCompactLPObj r past g ≤
      paretoBestCaseValue r past v normKind eta theta (assortmentsContaining i0) := by
  obtain ⟨hx_bin, hx_i0, hrel, hlin, hd, htheta⟩ := hfeas
  let S := indicatorToAssortment x
  have hS : S ∈ assortmentsContaining i0 :=
    indicatorToAssortment_mem_assortmentsContaining_iff.mpr hx_i0
  have hS1 := inter_past0_nonempty hpast0 hS
  have hcomp : IsNestedCompactLPFeasible r past v normKind eta S g f eps :=
    (isNestedRelaxedFlow_and_linearBounds_iff_compact hx_bin).mp ⟨hrel, hlin⟩
  have hle_best := nestedCompactLPObj_le_bestCase_of_feasible hr_inj hnest hpast_univ hU hS1 hcomp
  have hwc : theta ≤ worstCaseAssortmentRevenue r past v normKind eta S :=
    htheta.trans (worstCase_ge_of_penalizedDualFeasible hr_inj hnest hpast_univ hU hx_bin hS1 hd)
  have hS_pareto : S ∈ paretoFeasibleSet r past v normKind eta theta (assortmentsContaining i0) :=
    mem_paretoFeasibleSet.mpr ⟨hS, hwc⟩
  have hne : (paretoFeasibleSet r past v normKind eta theta (assortmentsContaining i0)).Nonempty :=
    ⟨S, hS_pareto⟩
  rw [paretoBestCaseValue_def, dite_eq_left hne]
  exact hle_best.trans
    (Finset.le_sup' (fun T ↦ bestCaseAssortmentRevenue r past v normKind eta T) hS_pareto)

/-- **MILP Attainment for `(RO-Pareto)` (`thm:nested_reform_pareto`, general `η ≥ 0`)**: whenever
`theta ≤ maxRobustAssortmentValue`, there exists an `IsNestedParetoMILPFeasible` tuple attaining
`paretoBestCaseValue`. -/
theorem exists_isNestedParetoMILPFeasible_eq_paretoBestCaseValue [Fintype α] [LinearOrder α]
    {r : α → ℝ}
    (hr_inj : Function.Injective r) (hr_nonneg : ∀ j, 0 ≤ r j) {rMax : ℝ}
    (hr_le : ∀ j, r j ≤ rMax) {past : Fin M → Finset α} [NeZero M]
    (hnest : IsNestedAssortmentFamily past) {i0 : α} (hpast0 : i0 ∈ past ⟨0, NeZero.pos M⟩)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta theta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty)
    (htheta : theta ≤ maxRobustAssortmentValue r past v normKind eta (assortmentsContaining i0)) :
    ∃ x g f eps αv β γ μ z ζ,
      IsNestedParetoMILPFeasible r past i0 v normKind eta theta rMax x g f eps αv β γ μ z ζ ∧
      nestedCompactLPObj r past g =
        paretoBestCaseValue r past v normKind eta theta (assortmentsContaining i0) := by
  have hne : (paretoFeasibleSet r past v normKind eta theta (assortmentsContaining i0)).Nonempty :=
    (paretoFeasibleSet_nonempty_iff (assortmentsContaining_nonempty i0)).mpr htheta
  obtain ⟨S, hS_pareto, hS_eq⟩ := Finset.exists_mem_eq_sup' hne
    (fun T ↦ bestCaseAssortmentRevenue r past v normKind eta T)
  obtain ⟨hS_mem, hS_wc⟩ := mem_paretoFeasibleSet.mp hS_pareto
  have hS1 := inter_past0_nonempty hpast0 hS_mem
  obtain ⟨g, f, eps, hcomp, hbest⟩ :=
    exists_isNestedCompactLPFeasible_eq_bestCaseAssortmentRevenue hr_inj hnest hpast_univ hU hS1
  obtain ⟨αv, β, γ, μ, z, ζ, hdual_feas, hdual_eq⟩ :=
    exists_isNestedRobustMILPFeasible_eq_worstCase hr_inj hr_nonneg hr_le hnest hpast0
      hpast_univ hU hS_mem
  obtain ⟨hx_bin, hx_i0, hd⟩ := hdual_feas
  have hlin : IsNestedRelaxedFlowFeasible r past v normKind eta g f eps ∧
      IsNestedLinearBlockedBounds r past (assortmentIndicator S) g := by
    have hcomp' : IsNestedCompactLPFeasible r past v normKind eta
        (indicatorToAssortment (assortmentIndicator S)) g f eps := by
      simpa [indicatorToAssortment_assortmentIndicator] using hcomp
    exact (isNestedRelaxedFlow_and_linearBounds_iff_compact hx_bin).mpr hcomp'
  refine ⟨assortmentIndicator S, g, f, eps, αv, β, γ, μ, z, ζ,
    ⟨hx_bin, hx_i0, hlin.1, hlin.2, hd, hS_wc.trans_eq hdual_eq.symm⟩, ?_⟩
  rw [paretoBestCaseValue_def, dite_eq_left hne]
  exact hbest.trans hS_eq.symm

/-- **MILP `sSup` Equivalence for `(RO-Pareto)` (`thm:nested_reform_pareto`, general `η ≥ 0`)**.
-/
theorem paretoBestCaseValue_eq_sSup_nestedParetoMILP [Fintype α] [LinearOrder α] {r : α → ℝ}
    (hr_inj : Function.Injective r) (hr_nonneg : ∀ j, 0 ≤ r j) {rMax : ℝ}
    (hr_le : ∀ j, r j ≤ rMax) {past : Fin M → Finset α} [NeZero M]
    (hnest : IsNestedAssortmentFamily past) {i0 : α} (hpast0 : i0 ∈ past ⟨0, NeZero.pos M⟩)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta theta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty)
    (htheta : theta ≤ maxRobustAssortmentValue r past v normKind eta (assortmentsContaining i0)) :
    paretoBestCaseValue r past v normKind eta theta (assortmentsContaining i0) =
      sSup {val : ℝ | ∃ x g f eps αv β γ μ z ζ,
        IsNestedParetoMILPFeasible r past i0 v normKind eta theta rMax x g f eps αv β γ μ z ζ ∧
          val = nestedCompactLPObj r past g} := by
  obtain ⟨x₀, g₀, f₀, eps₀, αv₀, β₀, γ₀, μ₀, z₀, ζ₀, hfeas₀, hobj₀⟩ :=
    exists_isNestedParetoMILPFeasible_eq_paretoBestCaseValue hr_inj hr_nonneg hr_le hnest
      hpast0 hpast_univ hU htheta
  have hGreatest : IsGreatest {val : ℝ | ∃ x g f eps αv β γ μ z ζ,
      IsNestedParetoMILPFeasible r past i0 v normKind eta theta rMax x g f eps αv β γ μ z ζ ∧
        val = nestedCompactLPObj r past g}
      (paretoBestCaseValue r past v normKind eta theta (assortmentsContaining i0)) := by
    refine ⟨⟨x₀, g₀, f₀, eps₀, αv₀, β₀, γ₀, μ₀, z₀, ζ₀, hfeas₀, hobj₀.symm⟩, ?_⟩
    rintro val ⟨x, g, f, eps, αv, β, γ, μ, z, ζ, hfeas, rfl⟩
    exact isNestedParetoMILPFeasible_le_paretoBestCaseValue hr_inj hnest
      hpast0 hpast_univ hU hfeas
  exact hGreatest.csSup_eq.symm

/-- **Zero-Tolerance (`η = 0`) MILP Attainment for `(RO-Pareto)` (`thm:nested_reform_pareto`)**. -/
theorem exists_isNestedParetoZeroMILPFeasible_eq_paretoBestCaseValue [Fintype α] [LinearOrder α]
    {r : α → ℝ}
    (hr_inj : Function.Injective r) (hr_nonneg : ∀ j, 0 ≤ r j) {rMax : ℝ}
    (hr_le : ∀ j, r j ≤ rMax) {past : Fin M → Finset α} [NeZero M]
    (hnest : IsNestedAssortmentFamily past) {i0 : α} (hpast0 : i0 ∈ past ⟨0, NeZero.pos M⟩)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {theta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind 0).Nonempty)
    (htheta : theta ≤ maxRobustAssortmentValue r past v normKind 0 (assortmentsContaining i0)) :
    ∃ x g f αv β γ,
      IsNestedParetoZeroMILPFeasible r past i0 v normKind theta rMax x g f αv β γ ∧
      nestedCompactLPObj r past g =
        paretoBestCaseValue r past v normKind 0 theta (assortmentsContaining i0) := by
  have hne : (paretoFeasibleSet r past v normKind 0 theta (assortmentsContaining i0)).Nonempty :=
    (paretoFeasibleSet_nonempty_iff (assortmentsContaining_nonempty i0)).mpr htheta
  obtain ⟨S, hS_pareto, hS_eq⟩ := Finset.exists_mem_eq_sup' hne
    (fun T ↦ bestCaseAssortmentRevenue r past v normKind 0 T)
  obtain ⟨hS_mem, hS_wc⟩ := mem_paretoFeasibleSet.mp hS_pareto
  have hS1 := inter_past0_nonempty hpast0 hS_mem
  obtain ⟨g, f, eps, hcomp, hbest⟩ :=
    exists_isNestedCompactLPFeasible_eq_bestCaseAssortmentRevenue hr_inj hnest hpast_univ hU hS1
  obtain ⟨hrel, hblk⟩ := isNestedCompactLPFeasible_iff.mp hcomp
  obtain ⟨hg0, hf0, hg_supp, hf_supp, hmarg, hout, hin, hlast, hnorm⟩ :=
    isNestedRelaxedFlowFeasible_iff.mp hrel
  have heps0 : ∀ m : Fin M, ∀ i ∈ past m, eps m i = 0 :=
    (assortmentErrNorm_le_zero_iff normKind past eps).mp hnorm
  have hrel0 : IsNestedRelaxedFlowFeasible r past v normKind 0 g f 0 := by
    rw [isNestedRelaxedFlowFeasible_iff]
    refine ⟨hg0, hf0, hg_supp, hf_supp, fun m i hi ↦ ?_, hout, hin, hlast, by simp⟩
    have hm := hmarg m i hi
    rw [heps0 m i hi] at hm
    simpa using hm
  have hcomp0 : IsNestedCompactLPFeasible r past v normKind 0 S g f 0 :=
    isNestedCompactLPFeasible_iff.mpr ⟨hrel0, hblk⟩
  let pen := nestedBigMPenalty r past rMax (assortmentIndicator S)
  have hpen_zero : ∀ y ∈ nestedRevenueStateVertices r past,
      y ∉ nestedRevenueBlockedVertices r past S → pen y = 0 := fun y hy hnb ↦
    nestedBigMPenalty_eq_zero_of_notMem_blocked hy hnb
  have hrMax_nonneg : 0 ≤ rMax := (hr_nonneg i0).trans (hr_le i0)
  have hpen_ge : ∀ y ∈ nestedRevenueBlockedVertices r past S, rMax ≤ pen y := fun y hy ↦
    nestedBigMPenalty_ge_of_mem_blocked hrMax_nonneg hy
  obtain ⟨g₀, f₀, eps₀, hg₀, _⟩ :=
    exists_isNestedRelaxedFlowFeasible_penalized_eq_worstCaseAssortmentRevenue
      hr_inj hnest hpast_univ hU hS1 pen hpen_zero
  obtain ⟨_, _, _, αv, β, γ, _, hd, _, hDopt, _⟩ :=
    exists_penalizedFlowDualZero_eq_primal (pen := pen) ⟨g₀, f₀, eps₀, hg₀⟩
  have hinf := nestedCompactLP_eq_sInf_penalizedLP hr_inj hr_nonneg hr_le hnest hpast_univ hU hS1
    pen hpen_ge hpen_zero
  have hssup := sInf_nestedPenalizedLP_zero_eq_sSup_dualZero (v := v) (normKind := normKind)
    (pen := pen) ⟨g₀, f₀, eps₀, hg₀⟩
  have hIsGreatest : IsGreatest {val : ℝ | ∃ αv' β' γ',
      IsPenalizedFlowDualZeroFeasible r past pen αv' β' γ' ∧
        val = penalizedFlowDualZeroObj past v αv'}
      (penalizedFlowDualZeroObj past v αv) :=
    ⟨⟨αv, β, γ, hd, rfl⟩, fun _ ⟨a, b, c, hd', hval⟩ ↦ hval ▸ hDopt a b c hd'⟩
  have hdual_eq : penalizedFlowDualZeroObj past v αv =
      worstCaseAssortmentRevenue r past v normKind 0 S := by
    rw [← hIsGreatest.csSup_eq, ← hssup, ← hinf]
  have hx_bin : IsBinaryVec (assortmentIndicator S) := fun i ↦ by
    rw [assortmentIndicator_apply]; split_ifs <;> [exact isBinary_one; exact isBinary_zero]
  have hx_i0 : assortmentIndicator S i0 = 1 :=
    (mem_iff_assortmentIndicator_eq_one).mp (mem_assortmentsContaining.mp hS_mem)
  have hlin : IsNestedLinearBlockedBounds r past (assortmentIndicator S) g := by
    have hcomp' : IsNestedCompactLPFeasible r past v normKind 0
        (indicatorToAssortment (assortmentIndicator S)) g f 0 := by
      simpa [indicatorToAssortment_assortmentIndicator] using hcomp0
    exact ((isNestedRelaxedFlow_and_linearBounds_iff_compact hx_bin).mpr hcomp').2
  refine ⟨assortmentIndicator S, g, f, αv, β, γ,
    ⟨hx_bin, hx_i0, hrel0, hlin, hd, hS_wc.trans_eq hdual_eq.symm⟩, ?_⟩
  rw [paretoBestCaseValue_def, dite_eq_left hne]
  exact hbest.trans hS_eq.symm

/-- **Zero-Tolerance (`η = 0`) MILP `sSup` Equivalence for `(RO-Pareto)`
(`thm:nested_reform_pareto`)**. -/
theorem paretoBestCaseValue_zero_eq_sSup_nestedParetoZeroMILP [Fintype α] [LinearOrder α] {r : α →
    ℝ}
    (hr_inj : Function.Injective r) (hr_nonneg : ∀ j, 0 ≤ r j) {rMax : ℝ}
    (hr_le : ∀ j, r j ≤ rMax) {past : Fin M → Finset α} [NeZero M]
    (hnest : IsNestedAssortmentFamily past) {i0 : α} (hpast0 : i0 ∈ past ⟨0, NeZero.pos M⟩)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {theta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind 0).Nonempty)
    (htheta : theta ≤ maxRobustAssortmentValue r past v normKind 0 (assortmentsContaining i0)) :
    paretoBestCaseValue r past v normKind 0 theta (assortmentsContaining i0) =
      sSup {val : ℝ | ∃ x g f αv β γ,
        IsNestedParetoZeroMILPFeasible r past i0 v normKind theta rMax x g f αv β γ ∧
          val = nestedCompactLPObj r past g} := by
  obtain ⟨x₀, g₀, f₀, αv₀, β₀, γ₀, hfeas₀, hobj₀⟩ :=
    exists_isNestedParetoZeroMILPFeasible_eq_paretoBestCaseValue hr_inj hr_nonneg hr_le hnest
      hpast0 hpast_univ hU htheta
  have hGreatest : IsGreatest {val : ℝ | ∃ x g f αv β γ,
      IsNestedParetoZeroMILPFeasible r past i0 v normKind theta rMax x g f αv β γ ∧
        val = nestedCompactLPObj r past g}
      (paretoBestCaseValue r past v normKind 0 theta (assortmentsContaining i0)) := by
    refine ⟨⟨x₀, g₀, f₀, αv₀, β₀, γ₀, hfeas₀, hobj₀.symm⟩, ?_⟩
    rintro val ⟨x, g, f, αv, β, γ, ⟨hx_bin, hx_i0, hrel0, hlin, hd, htheta'⟩, rfl⟩
    let S := indicatorToAssortment x
    have hS : S ∈ assortmentsContaining i0 :=
      indicatorToAssortment_mem_assortmentsContaining_iff.mpr hx_i0
    have hS1 := inter_past0_nonempty hpast0 hS
    have hcomp : IsNestedCompactLPFeasible r past v normKind 0 S g f 0 :=
      (isNestedRelaxedFlow_and_linearBounds_iff_compact hx_bin).mp ⟨hrel0, hlin⟩
    have hle_best := nestedCompactLPObj_le_bestCase_of_feasible hr_inj hnest hpast_univ hU hS1 hcomp
    have hwc : theta ≤ worstCaseAssortmentRevenue r past v normKind 0 S :=
      htheta'.trans (worstCase_zero_ge_of_penalizedDualZeroFeasible hr_inj hnest hpast_univ hU
        hx_bin hS1 hd)
    have hS_pareto : S ∈ paretoFeasibleSet r past v normKind 0 theta (assortmentsContaining i0) :=
      mem_paretoFeasibleSet.mpr ⟨hS, hwc⟩
    have hne : (paretoFeasibleSet r past v normKind 0 theta (assortmentsContaining i0)).Nonempty :=
      ⟨S, hS_pareto⟩
    rw [paretoBestCaseValue_def, dite_eq_left hne]
    exact hle_best.trans
      (Finset.le_sup' (fun T ↦ bestCaseAssortmentRevenue r past v normKind 0 T) hS_pareto)
  exact hGreatest.csSup_eq.symm

end ParetoMILP

/-! ### 2. Positive and Negative `Fin 2` Witness -/

section Witnesses

/-- Positive and negative `Fin 2` witness for `IsNestedParetoMILPFeasible`: on `r = ![0, 1]`,
`past = ![{0}, {0, 1}]`, `lam₀` uniform on `Equiv.Perm (Fin 2)` (`v = ![1, 0]` at stage `0`,
`![1/2, 1/2]` at stage `1`), threshold `θ = 1 / 2` is feasible and attained, whereas `θ = 2` is
infeasible for `IsNestedParetoMILPFeasible`. -/
theorem nestedParetoMILP_fin2_witness :
    let r : Fin 2 → ℝ := ![0, 1]
    let past : Fin 2 → Finset (Fin 2) := ![{0}, {0, 1}]
    let lam₀ : Equiv.Perm (Fin 2) → ℝ := fun _ ↦ 1 / 2
    let v : Fin 2 → Fin 2 → ℝ := fun m i ↦ rankingChoiceProb lam₀ (past m) i
    (∃ x g f eps αv β γ μ z ζ,
      IsNestedParetoMILPFeasible r past 0 v .l1 0 (1 / 2) 1 x g f eps αv β γ μ z ζ ∧
      nestedCompactLPObj r past g =
        paretoBestCaseValue r past v .l1 0 (1 / 2) (assortmentsContaining 0)) ∧
    (∃ x g f αv β γ,
      IsNestedParetoZeroMILPFeasible r past 0 v .l1 (1 / 2) 1 x g f αv β γ ∧
      nestedCompactLPObj r past g =
        paretoBestCaseValue r past v .l1 0 (1 / 2) (assortmentsContaining 0)) ∧
    (¬ ∃ x g f eps αv β γ μ z ζ,
      IsNestedParetoMILPFeasible r past 0 v .l1 0 2 1 x g f eps αv β γ μ z ζ) := by
  intro r past lam₀ v
  have hr_inj : Function.Injective r := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [r] at hab ⊢
  have hr_nonneg : ∀ j : Fin 2, 0 ≤ r j := fun j ↦ by fin_cases j <;> norm_num [r]
  have hr_le : ∀ j : Fin 2, r j ≤ 1 := fun j ↦ by fin_cases j <;> norm_num [r]
  have hnest : IsNestedAssortmentFamily past := by rw [isNestedAssortmentFamily_iff]; decide
  have hpast0 : (0 : Fin 2) ∈ past ⟨0, by decide⟩ := by decide
  have hpast_univ : past ⟨1, by decide⟩ = Finset.univ := by decide
  have hlam₀ : IsProbDist lam₀ := by
    rw [isProbDist_iff]
    refine ⟨fun _ ↦ by dsimp [lam₀]; norm_num, ?_⟩
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
        {1, Equiv.swap (0 : Fin 2) 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    norm_num [lam₀]
  have hU : (rankingAmbiguitySet past v .l1 0).Nonempty :=
    ⟨lam₀, (rankingAmbiguitySet_zero_iff past v .l1 lam₀).mpr ⟨hlam₀, fun _ _ _ ↦ rfl⟩⟩
  have htheta_ok : (1 / 2 : ℝ) ≤
      maxRobustAssortmentValue r past v .l1 0 (assortmentsContaining 0) := by
    have hmem : ({0, 1} : Finset (Fin 2)) ∈ assortmentsContaining 0 := by decide
    have hwc_ge : (1 / 2 : ℝ) ≤ worstCaseAssortmentRevenue r past v .l1 0 {0, 1} := by
      rw [le_worstCaseAssortmentRevenue_iff _ hU]
      intro lam hlam
      rw [rankingAmbiguitySet_zero_iff] at hlam
      rw [rankingExpectedRevenue_def]
      have h1 : r 1 * rankingChoiceProb lam {0, 1} 1 = 1 / 2 := by
        have := hlam.2 1 1 (by decide)
        have hp1 : past 1 = {0, 1} := rfl
        rw [hp1] at this
        rw [this]; norm_num [v, r, lam₀]
        have htop : topChoiceFinset (past 1) 1 = {Equiv.swap (0 : Fin 2) 1} := by decide
        rw [rankingChoiceProb_def, htop, Finset.sum_singleton]
      have h0 : r 0 * rankingChoiceProb lam {0, 1} 0 = 0 := by norm_num [r]
      have huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [huniv2, Finset.sum_pair (by decide), h0, h1]; norm_num
    exact hwc_ge.trans (worstCaseAssortmentRevenue_le_maxRobustAssortmentValue r past v .l1 0 hmem)
  have hneg : ¬ ∃ x g f eps αv β γ μ z ζ,
      IsNestedParetoMILPFeasible r past 0 v .l1 0 2 1 x g f eps αv β γ μ z ζ := by
    rw [exists_isNestedParetoMILPFeasible_iff hr_inj hr_nonneg hr_le hnest hpast0 hpast_univ hU]
    rintro ⟨S, hS⟩
    obtain ⟨_, hle⟩ := mem_paretoFeasibleSet.mp hS
    have hwc_le : worstCaseAssortmentRevenue r past v .l1 0 S ≤ 1 := by
      have hlam := hU.some_mem
      have hexp := worstCaseAssortmentRevenue_le_of_mem r S hlam
      have hprob := (mem_rankingAmbiguitySet.mp hlam).1
      have hrev_le : rankingExpectedRevenue r hU.some S ≤ 1 := by
        rw [rankingExpectedRevenue_eq_sum_assortment]
        calc ∑ i ∈ S, r i * rankingChoiceProb hU.some S i
            ≤ ∑ i ∈ S, 1 * rankingChoiceProb hU.some S i :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hr_le i)
                (rankingChoiceProb_nonneg hprob.1 S i)
          _ = ∑ i ∈ S, rankingChoiceProb hU.some S i := by simp
          _ ≤ 1 := by
            by_cases hSne : S.Nonempty
            · rw [sum_rankingChoiceProb_eq_sum _ hSne, hprob.2]
            · simp [Finset.not_nonempty_iff_eq_empty.mp hSne]
      exact hexp.trans hrev_le
    linarith
  exact ⟨exists_isNestedParetoMILPFeasible_eq_paretoBestCaseValue hr_inj hr_nonneg hr_le hnest
      hpast0 hpast_univ hU htheta_ok,
    exists_isNestedParetoZeroMILPFeasible_eq_paretoBestCaseValue hr_inj hr_nonneg hr_le hnest
      hpast0 hpast_univ hU htheta_ok,
    hneg⟩

end Witnesses

end Optimization

