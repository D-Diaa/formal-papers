/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.Robust.NestedFlowDuality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mixed-Integer Linear Reformulation for Nested Robust Assortment Optimization

This module establishes the mixed-integer linear optimization (MILP) reformulation of the robust
assortment optimization problem `max_{S ∈ assortmentsContaining i0} worstCaseAssortmentRevenue S`
under nested past assortments, for both general tolerance `eta ≥ 0` (`.l1` and `.lInf`) and
simplified zero-tolerance (`η = 0`), together with an explicit polynomial-size coordinate matrix
formulation `Optimization.MixedBinaryLinearForm` with `n` binary variables,
`O(poly(n, M))` continuous variables, and `O(poly(n, M))` linear constraints.

## Main declarations

* `Optimization.assortmentsContaining`, `Optimization.indicatorToAssortment`: valid assortments
  containing `i0` and bijection between binary indicators and assortments.
* `Optimization.IsNestedRobustMILPFeasible`, `Optimization.IsNestedRobustZeroMILPFeasible`:
  big-M dual MILP feasibility predicates for general `eta ≥ 0` and simplified `η = 0`.
* `Optimization.exists_isNestedRobustMILPFeasible_eq_maxRobustAssortmentValue`,
  `Optimization.maxRobustAssortmentValue_eq_sSup_nestedRobustMILP`: attainment and `sSup`
  equivalence for the general robust MILP.
* `Optimization.exists_isNestedRobustZeroMILPFeasible_eq_maxRobustAssortmentValue`,
  `Optimization.maxRobustAssortmentValue_zero_eq_sSup_nestedRobustZeroMILP`: attainment and `sSup`
  equivalence for the simplified zero-tolerance MILP.
* `Optimization.MixedBinaryLinearForm`,
  `Optimization.exists_mixedBinaryLinearForm_maxRobustAssortmentValue`: explicit finite-dimensional
  matrix MILP with `n` binary variables, `≤ 2 * M * (n + 1)^2 + 2 * M * (n + 1) + 2` continuous
  variables, and `≤ M * (n + 1)^4 + M * (n + 1)^2 + 5 * M * (n + 1) + 2 * n + 1` constraints.
* `Optimization.nestedRobustMILP_fin2_witness`: non-degenerate `Fin 2` positive and negative
  witness.

## Verification

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators Matrix

namespace Optimization

open ProbabilityTheory

/-! ### 1. Binary Assortment Representation -/

section BinaryAssortment

variable {α : Type*} [Fintype α]

/-- The collection of all assortments `S ⊆ α` containing the designated no-purchase element `i0`.
-/
@[expose]
def assortmentsContaining [DecidableEq α] (i0 : α) : Finset (Finset α) :=
  Finset.univ.filter fun S ↦ i0 ∈ S

/-- Definitional unfolding of `Optimization.assortmentsContaining`. -/
theorem assortmentsContaining_def [DecidableEq α] (i0 : α) :
    assortmentsContaining i0 = Finset.univ.filter fun S : Finset α ↦ i0 ∈ S :=
  rfl

/-- Membership characterization for `Optimization.assortmentsContaining`. -/
@[simp, grind =]
theorem mem_assortmentsContaining [DecidableEq α] {i0 : α} {S : Finset α} :
    S ∈ assortmentsContaining i0 ↔ i0 ∈ S := by
  simp [assortmentsContaining_def]

/-- `{i0}` belongs to `assortmentsContaining i0`, so `assortmentsContaining i0` is nonempty. -/
theorem assortmentsContaining_nonempty [DecidableEq α] (i0 : α) :
    (assortmentsContaining i0).Nonempty :=
  ⟨{i0}, mem_assortmentsContaining.mpr (Finset.mem_singleton_self i0)⟩

/-- Assortment encoded by a binary vector `x : α → ℝ` via `{i | x i = 1}`. -/
@[expose]
noncomputable def indicatorToAssortment (x : α → ℝ) : Finset α :=
  @Finset.filter α (fun i ↦ x i = 1) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Optimization.indicatorToAssortment`. -/
theorem indicatorToAssortment_def (x : α → ℝ) :
    indicatorToAssortment x =
      @Finset.filter α (fun i ↦ x i = 1) (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `Optimization.indicatorToAssortment`. -/
@[simp, grind =]
theorem mem_indicatorToAssortment {x : α → ℝ} {i : α} :
    i ∈ indicatorToAssortment x ↔ x i = 1 := by
  classical
  simp [indicatorToAssortment_def]

/-- For a binary vector `x`, `assortmentIndicator (indicatorToAssortment x) = x`. -/
theorem assortmentIndicator_indicatorToAssortment [DecidableEq α] {x : α → ℝ}
    (hx : IsBinaryVec x) :
    assortmentIndicator (indicatorToAssortment x) = x := by
  funext i
  rw [assortmentIndicator_apply]
  rcases hx i with h0 | h1
  · have hnot : i ∉ indicatorToAssortment x := by
      rw [mem_indicatorToAssortment, h0]; norm_num
    simp [hnot, h0]
  · have hmem : i ∈ indicatorToAssortment x := by
      rw [mem_indicatorToAssortment]; exact h1
    simp [hmem, h1]

/-- For any assortment `S`, `indicatorToAssortment (assortmentIndicator S) = S`. -/
theorem indicatorToAssortment_assortmentIndicator [DecidableEq α] (S : Finset α) :
    indicatorToAssortment (assortmentIndicator S) = S := by
  ext i
  rw [mem_indicatorToAssortment, ← mem_iff_assortmentIndicator_eq_one]

/-- When `x` is binary, `indicatorToAssortment x ∈ assortmentsContaining i0 ↔ x i0 = 1`. -/
theorem indicatorToAssortment_mem_assortmentsContaining_iff [DecidableEq α]
    {x : α → ℝ} {i0 : α} :
    indicatorToAssortment x ∈ assortmentsContaining i0 ↔ x i0 = 1 := by
  rw [mem_assortmentsContaining, mem_indicatorToAssortment]

end BinaryAssortment

/-! ### 2. Big-M Dual MILP Feasibility and Equivalence -/

section BigMDualMILP

variable {α : Type*} {M : ℕ}

/-- Feasibility predicate for the big-M dual MILP reformulation of `(RO)` with general residual
norm `normKind` and tolerance `eta ≥ 0`. -/
@[expose]
def IsNestedRobustMILPFeasible [DecidableEq α] (r : α → ℝ) (past : Fin M → Finset α)
    (i0 : α) (normKind : ErrNormKind) (rMax : ℝ) (x : α → ℝ) (αv : Fin M → α → ℝ)
    (β γ : Fin M × α × ℝ → ℝ) (μ z : ℝ) (ζ : Fin M → α → ℝ) : Prop :=
  IsBinaryVec x ∧ x i0 = 1 ∧
    IsPenalizedFlowDualFeasible r past normKind (nestedBigMPenalty r past rMax x)
      αv β γ μ z ζ

/-- Definitional unfolding of `Optimization.IsNestedRobustMILPFeasible`. -/
theorem isNestedRobustMILPFeasible_def [DecidableEq α] (r : α → ℝ) (past : Fin M → Finset α)
    (i0 : α) (normKind : ErrNormKind) (rMax : ℝ) (x : α → ℝ) (αv : Fin M → α → ℝ)
    (β γ : Fin M × α × ℝ → ℝ) (μ z : ℝ) (ζ : Fin M → α → ℝ) :
    IsNestedRobustMILPFeasible r past i0 normKind rMax x αv β γ μ z ζ =
      (IsBinaryVec x ∧ x i0 = 1 ∧
        IsPenalizedFlowDualFeasible r past normKind (nestedBigMPenalty r past rMax x)
          αv β γ μ z ζ) :=
  rfl

/-- Logical equivalence unfolding `Optimization.IsNestedRobustMILPFeasible`. -/
@[simp, grind =]
theorem isNestedRobustMILPFeasible_iff [DecidableEq α] {r : α → ℝ} {past : Fin M → Finset α}
    {i0 : α} {normKind : ErrNormKind} {rMax : ℝ} {x : α → ℝ} {αv : Fin M → α → ℝ}
    {β γ : Fin M × α × ℝ → ℝ} {μ z : ℝ} {ζ : Fin M → α → ℝ} :
    IsNestedRobustMILPFeasible r past i0 normKind rMax x αv β γ μ z ζ ↔
      IsBinaryVec x ∧ x i0 = 1 ∧
        IsPenalizedFlowDualFeasible r past normKind (nestedBigMPenalty r past rMax x)
          αv β γ μ z ζ :=
  Iff.rfl

/-- Simplified zero-tolerance (`η = 0`) feasibility predicate for the big-M dual MILP
reformulation of `(RO)`. -/
@[expose]
def IsNestedRobustZeroMILPFeasible [DecidableEq α] (r : α → ℝ) (past : Fin M → Finset α)
    (i0 : α) (rMax : ℝ) (x : α → ℝ) (αv : Fin M → α → ℝ) (β γ : Fin M × α × ℝ → ℝ) : Prop :=
  IsBinaryVec x ∧ x i0 = 1 ∧
    IsPenalizedFlowDualZeroFeasible r past (nestedBigMPenalty r past rMax x) αv β γ

/-- Definitional unfolding of `Optimization.IsNestedRobustZeroMILPFeasible`. -/
theorem isNestedRobustZeroMILPFeasible_def [DecidableEq α] (r : α → ℝ) (past : Fin M → Finset α)
    (i0 : α) (rMax : ℝ) (x : α → ℝ) (αv : Fin M → α → ℝ) (β γ : Fin M × α × ℝ → ℝ) :
    IsNestedRobustZeroMILPFeasible r past i0 rMax x αv β γ =
      (IsBinaryVec x ∧ x i0 = 1 ∧
        IsPenalizedFlowDualZeroFeasible r past (nestedBigMPenalty r past rMax x) αv β γ) :=
  rfl

/-- Logical equivalence unfolding `Optimization.IsNestedRobustZeroMILPFeasible`. -/
@[simp, grind =]
theorem isNestedRobustZeroMILPFeasible_iff [DecidableEq α] {r : α → ℝ} {past : Fin M → Finset α}
    {i0 : α} {rMax : ℝ} {x : α → ℝ} {αv : Fin M → α → ℝ} {β γ : Fin M × α × ℝ → ℝ} :
    IsNestedRobustZeroMILPFeasible r past i0 rMax x αv β γ ↔
      IsBinaryVec x ∧ x i0 = 1 ∧
        IsPenalizedFlowDualZeroFeasible r past (nestedBigMPenalty r past rMax x) αv β γ :=
  Iff.rfl

private theorem eta_nonneg_of_ambiguitySet_nonempty [Fintype α] [LinearOrder α] {past : Fin M →
    Finset α}
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) : 0 ≤ eta := by
  obtain ⟨lam, hlam⟩ := hU
  obtain ⟨_, hnorm⟩ := (mem_rankingAmbiguitySet_iff_norm_sub_le).mp hlam
  exact (assortmentErrNorm_nonneg normKind past _).trans hnorm

private theorem inter_past_zero_nonempty_of_mem [Fintype α] [DecidableEq α] [NeZero M]
    {past : Fin M → Finset α} {i0 : α}
    (hpast0 : i0 ∈ past ⟨0, NeZero.pos M⟩) {S : Finset α}
    (hS : S ∈ assortmentsContaining i0) :
    (S ∩ past ⟨0, NeZero.pos M⟩).Nonempty :=
  ⟨i0, Finset.mem_inter.mpr ⟨mem_assortmentsContaining.mp hS, hpast0⟩⟩

/-- For any fixed assortment `S` with `i0 ∈ S`, strong duality of the penalized layered-flow LP
produces an `IsNestedRobustMILPFeasible` solution `(assortmentIndicator S, αv, β, γ, μ, z, ζ)`
attaining `worstCaseAssortmentRevenue r past v normKind eta S`. -/
theorem exists_isNestedRobustMILPFeasible_eq_worstCase [Fintype α] [LinearOrder α] {r : α → ℝ}
    (hr_inj : Function.Injective r)
    (hr_nonneg : ∀ j, 0 ≤ r j) {rMax : ℝ} (hr_le : ∀ j, r j ≤ rMax)
    {past : Fin M → Finset α} [NeZero M] (hnest : IsNestedAssortmentFamily past)
    {i0 : α} (hpast0 : i0 ∈ past ⟨0, NeZero.pos M⟩)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty)
    {S : Finset α} (hS : S ∈ assortmentsContaining i0) :
    ∃ (αv : Fin M → α → ℝ) (β γ : Fin M × α × ℝ → ℝ) (μ z : ℝ) (ζ : Fin M → α → ℝ),
      IsNestedRobustMILPFeasible r past i0 normKind rMax (assortmentIndicator S)
        αv β γ μ z ζ ∧
      penalizedFlowDualObj past v normKind eta αv μ z ζ =
        worstCaseAssortmentRevenue r past v normKind eta S := by
  have hS1 := inter_past_zero_nonempty_of_mem hpast0 hS
  have heta := eta_nonneg_of_ambiguitySet_nonempty hU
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
  have hinf := nestedCompactLP_eq_sInf_penalizedLP hr_inj hr_nonneg hr_le hnest hpast_univ hU hS1
    pen hpen_ge hpen_zero
  have hssup := sInf_nestedPenalizedLP_eq_sSup_dual (v := v) (pen := pen) heta
    ⟨g₀, f₀, eps₀, hg₀⟩
  obtain ⟨g₁, f₁, eps₁, αv₁, β₁, γ₁, μ₁, z₁, ζ₁, hg₁, hd₁, _, hDopt₁, hEq₁⟩ :=
    exists_penalizedFlowDual_eq_primal (pen := pen) heta ⟨g₀, f₀, eps₀, hg₀⟩
  have hdual_val : penalizedFlowDualObj past v normKind eta αv₁ μ₁ z₁ ζ₁ =
      worstCaseAssortmentRevenue r past v normKind eta S := by
    have hIsGreatest : IsGreatest {val : ℝ | ∃ αv' β' γ' μ' z' ζ',
        IsPenalizedFlowDualFeasible r past normKind pen αv' β' γ' μ' z' ζ' ∧
          val = penalizedFlowDualObj past v normKind eta αv' μ' z' ζ'}
        (penalizedFlowDualObj past v normKind eta αv₁ μ₁ z₁ ζ₁) :=
      ⟨⟨αv₁, β₁, γ₁, μ₁, z₁, ζ₁, hd₁, rfl⟩,
        fun _ ⟨a, b, c, d, e, f, hd', hval⟩ ↦ hval ▸ hDopt₁ a b c d e f hd'⟩
    rw [← hIsGreatest.csSup_eq, ← hssup, ← hinf]
  have hx_bin : IsBinaryVec (assortmentIndicator S) := fun i ↦ by
    rw [assortmentIndicator_apply]
    split_ifs
    · exact isBinary_one
    · exact isBinary_zero
  have hx_i0 : assortmentIndicator S i0 = 1 :=
    (mem_iff_assortmentIndicator_eq_one).mp (mem_assortmentsContaining.mp hS)
  exact ⟨αv₁, β₁, γ₁, μ₁, z₁, ζ₁, ⟨hx_bin, hx_i0, hd₁⟩, hdual_val⟩

/-- Weak duality upper bound: every `IsNestedRobustMILPFeasible` tuple achieves dual objective at
most `worstCaseAssortmentRevenue` of its encoded assortment, hence at most
`maxRobustAssortmentValue`. -/
theorem isNestedRobustMILPFeasible_le_maxRobustAssortmentValue [Fintype α] [LinearOrder α]
    {r : α → ℝ} (hr_inj : Function.Injective r) {rMax : ℝ}
    {past : Fin M → Finset α} [NeZero M]
    (hnest : IsNestedAssortmentFamily past) {i0 : α} (hpast0 : i0 ∈ past ⟨0, NeZero.pos M⟩)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty)
    {x : α → ℝ} {αv : Fin M → α → ℝ} {β γ : Fin M × α × ℝ → ℝ} {μ z : ℝ} {ζ : Fin M → α → ℝ}
    (hfeas : IsNestedRobustMILPFeasible r past i0 normKind rMax x αv β γ μ z ζ) :
    penalizedFlowDualObj past v normKind eta αv μ z ζ ≤
      maxRobustAssortmentValue r past v normKind eta (assortmentsContaining i0) := by
  obtain ⟨hx_bin, hx_i0, hd⟩ := hfeas
  let S := indicatorToAssortment x
  have hS : S ∈ assortmentsContaining i0 :=
    indicatorToAssortment_mem_assortmentsContaining_iff.mpr hx_i0
  have hS1 := inter_past_zero_nonempty_of_mem hpast0 hS
  have hx_eq : x = assortmentIndicator S := (assortmentIndicator_indicatorToAssortment hx_bin).symm
  rw [hx_eq] at hd
  let pen := nestedBigMPenalty r past rMax (assortmentIndicator S)
  have hpen_zero : ∀ y ∈ nestedRevenueStateVertices r past,
      y ∉ nestedRevenueBlockedVertices r past S → pen y = 0 := fun y hy hnb ↦
    nestedBigMPenalty_eq_zero_of_notMem_blocked hy hnb
  obtain ⟨g₀, f₀, eps₀, hg₀, heq₀⟩ :=
    exists_isNestedRelaxedFlowFeasible_penalized_eq_worstCaseAssortmentRevenue
      hr_inj hnest hpast_univ hU hS1 pen hpen_zero
  have hle_wc : penalizedFlowDualObj past v normKind eta αv μ z ζ ≤
      worstCaseAssortmentRevenue r past v normKind eta S := by
    rw [← heq₀]
    exact penalizedFlow_weak_duality hg₀ hd
  exact hle_wc.trans
    (worstCaseAssortmentRevenue_le_maxRobustAssortmentValue r past v normKind eta hS)

/-- **MILP Attainment for `(RO)` (`thm:lp_reform_nested`, general `η ≥ 0`)**: there exists a
feasible MILP tuple attaining `maxRobustAssortmentValue`. -/
theorem exists_isNestedRobustMILPFeasible_eq_maxRobustAssortmentValue [Fintype α] [LinearOrder
    α] {r : α → ℝ}
    (hr_inj : Function.Injective r) (hr_nonneg : ∀ j, 0 ≤ r j) {rMax : ℝ}
    (hr_le : ∀ j, r j ≤ rMax) {past : Fin M → Finset α} [NeZero M]
    (hnest : IsNestedAssortmentFamily past) {i0 : α} (hpast0 : i0 ∈ past ⟨0, NeZero.pos M⟩)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) :
    ∃ (x : α → ℝ) (αv : Fin M → α → ℝ) (β γ : Fin M × α × ℝ → ℝ) (μ z : ℝ) (ζ : Fin M → α → ℝ),
      IsNestedRobustMILPFeasible r past i0 normKind rMax x αv β γ μ z ζ ∧
      penalizedFlowDualObj past v normKind eta αv μ z ζ =
        maxRobustAssortmentValue r past v normKind eta (assortmentsContaining i0) := by
  obtain ⟨S, hS, heq_S⟩ := exists_mem_eq_maxRobustAssortmentValue r past v normKind eta
    (assortmentsContaining_nonempty i0)
  obtain ⟨αv, β, γ, μ, z, ζ, hfeas, hobj⟩ :=
    exists_isNestedRobustMILPFeasible_eq_worstCase hr_inj hr_nonneg hr_le hnest hpast0 hpast_univ
      hU hS
  exact ⟨assortmentIndicator S, αv, β, γ, μ, z, ζ, hfeas, hobj.trans heq_S⟩

/-- **MILP `sSup` Equivalence for `(RO)` (`thm:lp_reform_nested`, general `η ≥ 0`)**:
`maxRobustAssortmentValue` equals the supremum of the dual objective over all
`IsNestedRobustMILPFeasible` tuples. -/
theorem maxRobustAssortmentValue_eq_sSup_nestedRobustMILP [Fintype α] [LinearOrder α] {r : α → ℝ}
    (hr_inj : Function.Injective r) (hr_nonneg : ∀ j, 0 ≤ r j) {rMax : ℝ}
    (hr_le : ∀ j, r j ≤ rMax) {past : Fin M → Finset α} [NeZero M]
    (hnest : IsNestedAssortmentFamily past) {i0 : α} (hpast0 : i0 ∈ past ⟨0, NeZero.pos M⟩)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) :
    maxRobustAssortmentValue r past v normKind eta (assortmentsContaining i0) =
      sSup {val : ℝ | ∃ x αv β γ μ z ζ,
        IsNestedRobustMILPFeasible r past i0 normKind rMax x αv β γ μ z ζ ∧
          val = penalizedFlowDualObj past v normKind eta αv μ z ζ} := by
  obtain ⟨x₀, αv₀, β₀, γ₀, μ₀, z₀, ζ₀, hfeas₀, hobj₀⟩ :=
    exists_isNestedRobustMILPFeasible_eq_maxRobustAssortmentValue hr_inj hr_nonneg hr_le hnest
      hpast0 hpast_univ hU
  have hGreatest : IsGreatest {val : ℝ | ∃ x αv β γ μ z ζ,
      IsNestedRobustMILPFeasible r past i0 normKind rMax x αv β γ μ z ζ ∧
        val = penalizedFlowDualObj past v normKind eta αv μ z ζ}
      (maxRobustAssortmentValue r past v normKind eta (assortmentsContaining i0)) := by
    refine ⟨⟨x₀, αv₀, β₀, γ₀, μ₀, z₀, ζ₀, hfeas₀, hobj₀.symm⟩, ?_⟩
    rintro val ⟨x, αv, β, γ, μ, z, ζ, hfeas, rfl⟩
    exact isNestedRobustMILPFeasible_le_maxRobustAssortmentValue hr_inj hnest
      hpast0 hpast_univ hU hfeas
  exact hGreatest.csSup_eq.symm

/-- **Zero-Tolerance (`η = 0`) MILP Attainment for `(RO)` (`thm:lp_reform_nested`)**: there exists
a simplified `(x, αv, β, γ)` feasible tuple attaining `maxRobustAssortmentValue` at `η = 0`. -/
theorem exists_isNestedRobustZeroMILPFeasible_eq_maxRobustAssortmentValue [Fintype α]
    [LinearOrder α] {r : α → ℝ}
    (hr_inj : Function.Injective r) (hr_nonneg : ∀ j, 0 ≤ r j) {rMax : ℝ}
    (hr_le : ∀ j, r j ≤ rMax) {past : Fin M → Finset α} [NeZero M]
    (hnest : IsNestedAssortmentFamily past) {i0 : α} (hpast0 : i0 ∈ past ⟨0, NeZero.pos M⟩)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind}
    (hU : (rankingAmbiguitySet past v normKind 0).Nonempty) :
    ∃ (x : α → ℝ) (αv : Fin M → α → ℝ) (β γ : Fin M × α × ℝ → ℝ),
      IsNestedRobustZeroMILPFeasible r past i0 rMax x αv β γ ∧
      penalizedFlowDualZeroObj past v αv =
        maxRobustAssortmentValue r past v normKind 0 (assortmentsContaining i0) := by
  obtain ⟨S, hS, heq_S⟩ := exists_mem_eq_maxRobustAssortmentValue r past v normKind 0
    (assortmentsContaining_nonempty i0)
  have hS1 := inter_past_zero_nonempty_of_mem hpast0 hS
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
  obtain ⟨g₁, f₁, eps₁, αv₁, β₁, γ₁, _, hd₁, _, hDopt₁, _⟩ :=
    exists_penalizedFlowDualZero_eq_primal (pen := pen) ⟨g₀, f₀, eps₀, hg₀⟩
  have hinf := nestedCompactLP_eq_sInf_penalizedLP hr_inj hr_nonneg hr_le hnest hpast_univ hU hS1
    pen hpen_ge hpen_zero
  have hssup := sInf_nestedPenalizedLP_zero_eq_sSup_dualZero (v := v) (normKind := normKind)
    (pen := pen) ⟨g₀, f₀, eps₀, hg₀⟩
  have hIsGreatest : IsGreatest {val : ℝ | ∃ αv' β' γ',
      IsPenalizedFlowDualZeroFeasible r past pen αv' β' γ' ∧
        val = penalizedFlowDualZeroObj past v αv'}
      (penalizedFlowDualZeroObj past v αv₁) :=
    ⟨⟨αv₁, β₁, γ₁, hd₁, rfl⟩, fun _ ⟨a, b, c, hd', hval⟩ ↦ hval ▸ hDopt₁ a b c hd'⟩
  have hdual_val : penalizedFlowDualZeroObj past v αv₁ =
      worstCaseAssortmentRevenue r past v normKind 0 S := by
    rw [← hIsGreatest.csSup_eq, ← hssup, ← hinf]
  have hx_bin : IsBinaryVec (assortmentIndicator S) := fun i ↦ by
    rw [assortmentIndicator_apply]; split_ifs <;> [exact isBinary_one; exact isBinary_zero]
  have hx_i0 : assortmentIndicator S i0 = 1 :=
    (mem_iff_assortmentIndicator_eq_one).mp (mem_assortmentsContaining.mp hS)
  exact ⟨assortmentIndicator S, αv₁, β₁, γ₁, ⟨hx_bin, hx_i0, hd₁⟩, hdual_val.trans heq_S⟩

/-- **Zero-Tolerance (`η = 0`) MILP `sSup` Equivalence for `(RO)` (`thm:lp_reform_nested`)**. -/
theorem maxRobustAssortmentValue_zero_eq_sSup_nestedRobustZeroMILP [Fintype α] [LinearOrder α]
    {r : α → ℝ}
    (hr_inj : Function.Injective r) (hr_nonneg : ∀ j, 0 ≤ r j) {rMax : ℝ}
    (hr_le : ∀ j, r j ≤ rMax) {past : Fin M → Finset α} [NeZero M]
    (hnest : IsNestedAssortmentFamily past) {i0 : α} (hpast0 : i0 ∈ past ⟨0, NeZero.pos M⟩)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind}
    (hU : (rankingAmbiguitySet past v normKind 0).Nonempty) :
    maxRobustAssortmentValue r past v normKind 0 (assortmentsContaining i0) =
      sSup {val : ℝ | ∃ x αv β γ,
        IsNestedRobustZeroMILPFeasible r past i0 rMax x αv β γ ∧
          val = penalizedFlowDualZeroObj past v αv} := by
  obtain ⟨x₀, αv₀, β₀, γ₀, hfeas₀, hobj₀⟩ :=
    exists_isNestedRobustZeroMILPFeasible_eq_maxRobustAssortmentValue hr_inj hr_nonneg hr_le hnest
      hpast0 hpast_univ hU
  have hGreatest : IsGreatest {val : ℝ | ∃ x αv β γ,
      IsNestedRobustZeroMILPFeasible r past i0 rMax x αv β γ ∧
        val = penalizedFlowDualZeroObj past v αv}
      (maxRobustAssortmentValue r past v normKind 0 (assortmentsContaining i0)) := by
    refine ⟨⟨x₀, αv₀, β₀, γ₀, hfeas₀, hobj₀.symm⟩, ?_⟩
    rintro val ⟨x, αv, β, γ, ⟨hx_bin, hx_i0, hd⟩, rfl⟩
    let S := indicatorToAssortment x
    have hS : S ∈ assortmentsContaining i0 :=
      indicatorToAssortment_mem_assortmentsContaining_iff.mpr hx_i0
    have hS1 := inter_past_zero_nonempty_of_mem hpast0 hS
    have hx_eq : x = assortmentIndicator S :=
      (assortmentIndicator_indicatorToAssortment hx_bin).symm
    rw [hx_eq] at hd
    let pen := nestedBigMPenalty r past rMax (assortmentIndicator S)
    have hpen_zero : ∀ y ∈ nestedRevenueStateVertices r past,
        y ∉ nestedRevenueBlockedVertices r past S → pen y = 0 := fun y hy hnb ↦
      nestedBigMPenalty_eq_zero_of_notMem_blocked hy hnb
    obtain ⟨g₀, f₀, eps₀, hg₀, heq₀⟩ :=
      exists_isNestedRelaxedFlowFeasible_penalized_eq_worstCaseAssortmentRevenue
        hr_inj hnest hpast_univ hU hS1 pen hpen_zero
    have hle_wc : penalizedFlowDualZeroObj past v αv ≤
        worstCaseAssortmentRevenue r past v normKind 0 S := by
      rw [← heq₀]
      exact penalizedFlowZero_weak_duality hg₀ hd
    exact hle_wc.trans
      (worstCaseAssortmentRevenue_le_maxRobustAssortmentValue r past v normKind 0 hS)
  exact hGreatest.csSup_eq.symm

end BigMDualMILP

/-! ### 3. Explicit Polynomial-Size Coordinate Matrix MILP -/

section PolySizeMILP

/-- Finite-dimensional mixed-binary linear optimization instance with `nBin` binary variables,
`nCont` continuous variables, and `nCons` linear inequality constraints `A *ᵥ w ≤ b`. -/
structure MixedBinaryLinearForm (nBin nCont nCons : ℕ) where
  /-- Constraint matrix on `(continuous, binary)` variables. -/
  A : Matrix (Fin nCons) (Fin nCont ⊕ Fin nBin) ℝ
  /-- Right-hand side vector. -/
  b : Fin nCons → ℝ
  /-- Objective vector. -/
  c : Fin nCont ⊕ Fin nBin → ℝ

/-- Feasible set of a `MixedBinaryLinearForm`: vectors `w` satisfying `A *ᵥ w ≤ b` with binary
coordinates on the `Fin nBin` block. -/
@[expose]
def MixedBinaryLinearForm.feasibleSet {nBin nCont nCons : ℕ}
    (F : MixedBinaryLinearForm nBin nCont nCons) : Set (Fin nCont ⊕ Fin nBin → ℝ) :=
  {w | F.A *ᵥ w ≤ F.b ∧ ∀ j : Fin nBin, IsBinary (w (.inr j))}

/-- Definitional unfolding of `Optimization.MixedBinaryLinearForm.feasibleSet`. -/
theorem MixedBinaryLinearForm.feasibleSet_def {nBin nCont nCons : ℕ}
    (F : MixedBinaryLinearForm nBin nCont nCons) :
    F.feasibleSet = {w | F.A *ᵥ w ≤ F.b ∧ ∀ j : Fin nBin, IsBinary (w (.inr j))} :=
  rfl

/-- Membership characterization for `Optimization.MixedBinaryLinearForm.feasibleSet`. -/
@[simp, grind =]
theorem MixedBinaryLinearForm.mem_feasibleSet {nBin nCont nCons : ℕ}
    {F : MixedBinaryLinearForm nBin nCont nCons} {w : Fin nCont ⊕ Fin nBin → ℝ} :
    w ∈ F.feasibleSet ↔ F.A *ᵥ w ≤ F.b ∧ ∀ j : Fin nBin, IsBinary (w (.inr j)) :=
  Iff.rfl

private noncomputable def penaltyCoeff {α : Type*} [DecidableEq α] {M : ℕ}
    (r : α → ℝ) (past : Fin M → Finset α)
    (rMax : ℝ) (v : Fin M × α × ℝ) (a : α) : ℝ :=
  (if a = v.2.1 ∧ v.2.1 ∈ freshAssortmentBlock past v.1 ∧ v.2.2 ≠ r v.2.1 then rMax else 0) +
  (if a = v.2.1 ∧ v.2.1 ∉ freshAssortmentBlock past v.1 ∧
      v.2.2 ∈ (freshAssortmentBlock past v.1).image r then rMax else 0) -
  (if a ∈ freshAssortmentBlock past v.1 ∧ r a = v.2.2 then rMax else 0)

private theorem nestedBigMPenalty_eq_const_add_sum {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (r : α → ℝ) (past : Fin M → Finset α) (rMax : ℝ) (i0 : α) {x : α → ℝ} (hx0 : x i0 = 1)
    (v : Fin M × α × ℝ) :
    nestedBigMPenalty r past rMax x v =
      (penaltyCoeff r past rMax v i0 +
          ∑ j ∈ freshAssortmentBlock past v.1, if r j = v.2.2 then rMax else 0) +
        ∑ j : {i : α // i ≠ i0}, penaltyCoeff r past rMax v j.1 * x j.1 := by
  classical
  have hsum_all : (∑ a : α, penaltyCoeff r past rMax v a * x a) +
      (∑ j ∈ freshAssortmentBlock past v.1, if r j = v.2.2 then rMax else 0) =
      nestedBigMPenalty r past rMax x v := by
    have hsplit : ∀ a : α, penaltyCoeff r past rMax v a * x a =
        (if a = v.2.1 ∧ v.2.1 ∈ freshAssortmentBlock past v.1 ∧ v.2.2 ≠ r v.2.1
          then rMax * x a else 0) +
        (if a = v.2.1 ∧ v.2.1 ∉ freshAssortmentBlock past v.1 ∧
            v.2.2 ∈ (freshAssortmentBlock past v.1).image r then rMax * x a else 0) -
        (if a ∈ freshAssortmentBlock past v.1 ∧ r a = v.2.2 then rMax * x a else 0) := by
      intro a; dsimp [penaltyCoeff]; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ a : α, if a = v.2.1 ∧ v.2.1 ∈ freshAssortmentBlock past v.1 ∧ v.2.2 ≠ r v.2.1
          then rMax * x a else 0) =
        if v.2.1 ∈ freshAssortmentBlock past v.1 ∧ v.2.2 ≠ r v.2.1
          then rMax * x v.2.1 else 0 := by
      rw [Finset.sum_eq_single v.2.1]
      · split_ifs <;> simp_all
      · intro a _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have h2 : (∑ a : α, if a = v.2.1 ∧ v.2.1 ∉ freshAssortmentBlock past v.1 ∧
            v.2.2 ∈ (freshAssortmentBlock past v.1).image r then rMax * x a else 0) =
        if v.2.1 ∉ freshAssortmentBlock past v.1 ∧ v.2.2 ∈ (freshAssortmentBlock past v.1).image r
          then rMax * x v.2.1 else 0 := by
      rw [Finset.sum_eq_single v.2.1]
      · split_ifs <;> simp_all
      · intro a _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have h3 : (∑ a : α, if a ∈ freshAssortmentBlock past v.1 ∧ r a = v.2.2
          then rMax * x a else 0) =
        ∑ j ∈ freshAssortmentBlock past v.1, if r j = v.2.2 then rMax * x j else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (freshAssortmentBlock past v.1))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_; simp [hj]
      · intro a _ hnot; simp [hnot]
    rw [h1, h2, h3, nestedBigMPenalty_def]
    have hsub : (∑ j ∈ freshAssortmentBlock past v.1, if r j = v.2.2 then rMax else 0) -
        (∑ j ∈ freshAssortmentBlock past v.1, if r j = v.2.2 then rMax * x j else 0) =
        ∑ j ∈ freshAssortmentBlock past v.1, if v.2.2 = r j then rMax * (1 - x j) else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : r j = v.2.2
      · simp only [hj, ite_true]; ring
      · simp only [hj, Ne.symm hj, ite_false]; ring
    linarith
  have hsplit_i0 : (∑ a : α, penaltyCoeff r past rMax v a * x a) =
      penaltyCoeff r past rMax v i0 +
        ∑ j : {i : α // i ≠ i0}, penaltyCoeff r past rMax v j.1 * x j.1 := by
    rw [← Finset.add_sum_erase Finset.univ (fun a ↦ penaltyCoeff r past rMax v a * x a)
      (Finset.mem_univ i0), hx0, mul_one]
    congr 1
    rw [← Finset.sum_coe_sort (Finset.univ.erase i0)]
    refine Finset.sum_bij (fun a _ ↦ ⟨a.1, (Finset.mem_erase.mp a.2).1⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {i : α // i ≠ i0} → α) h))
      (fun b _ ↦ ⟨⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  linarith

private abbrev PIdx {α : Type*} {M : ℕ} (past : Fin M → Finset α) :=
  {p : Fin M × α // p ∈ activePastPairs past}

private abbrev VIdx {α : Type*} [DecidableEq α] {M : ℕ} (r : α → ℝ)
    (past : Fin M → Finset α) :=
  {x : Fin M × α × ℝ // x ∈ nestedRevenueStateVertices r past}

private abbrev EIdx {α : Type*} [DecidableEq α] {M : ℕ} (r : α → ℝ)
    (past : Fin M → Finset α) :=
  {e : (Fin M × α × ℝ) × (Fin M × α × ℝ) // e ∈ nestedRevenueStateEdges r past}

private abbrev MilpContIdx {α : Type*} [DecidableEq α] {M : ℕ} (r : α → ℝ)
    (past : Fin M → Finset α) :=
  PIdx past ⊕ VIdx r past ⊕ VIdx r past ⊕ (Unit ⊕ Unit) ⊕ PIdx past

private abbrev MilpRowIdx {α : Type*} [DecidableEq α] {M : ℕ} (r : α → ℝ)
    (past : Fin M → Finset α) (i0 : α) :=
  {i : α // i ≠ i0} ⊕ {i : α // i ≠ i0} ⊕ VIdx r past ⊕ EIdx r past ⊕
    Unit ⊕ PIdx past ⊕ PIdx past ⊕ PIdx past ⊕ PIdx past ⊕ PIdx past

private theorem card_activePastPairs_le {α : Type*} [Fintype α] {M : ℕ}
    (past : Fin M → Finset α) :
    (activePastPairs past).card ≤ M * Fintype.card α := by
  classical
  rw [activePastPairs_def, Finset.card_map, Finset.card_sigma]
  calc
    ∑ m : Fin M, (past m).card ≤ ∑ _m : Fin M, Fintype.card α :=
      Finset.sum_le_sum fun m _ ↦ Finset.card_le_univ (past m)
    _ = M * Fintype.card α := by simp

/-- **Polynomial-Size Matrix MILP Reformulation (`thm:lp_reform_nested`)**: for any nested past
assortment family on `n + 1` products (`|α| = n + 1`), there exists an explicit finite-dimensional
`MixedBinaryLinearForm n nCont nCons` with `n` binary variables,
`nCont ≤ 2 * M * (n + 1)^2 + 2 * M * (n + 1) + 2` continuous variables, and
`nCons ≤ M * (n + 1)^4 + M * (n + 1)^2 + 5 * M * (n + 1) + 2 * n + 1` linear inequality constraints
whose feasible set is nonempty and whose attained supremum equals `maxRobustAssortmentValue`. -/
theorem exists_mixedBinaryLinearForm_maxRobustAssortmentValue {α : Type*} [Fintype α]
    [LinearOrder α] {n M : ℕ} [NeZero M] (hcard : Fintype.card α = n + 1)
    {r : α → ℝ} (hr_inj : Function.Injective r) (hr_nonneg : ∀ j, 0 ≤ r j)
    {rMax : ℝ} (hr_le : ∀ j, r j ≤ rMax)
    {past : Fin M → Finset α} (hnest : IsNestedAssortmentFamily past)
    {i0 : α} (hpast0 : i0 ∈ past ⟨0, NeZero.pos M⟩)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty) :
    ∃ (nCont nCons : ℕ) (F : MixedBinaryLinearForm n nCont nCons),
      nCont ≤ 2 * M * (n + 1) ^ 2 + 2 * M * (n + 1) + 2 ∧
      nCons ≤ M * (n + 1) ^ 4 + M * (n + 1) ^ 2 + 5 * M * (n + 1) + 2 * n + 1 ∧
      F.feasibleSet.Nonempty ∧
      (∃ w ∈ F.feasibleSet,
        F.c ⬝ᵥ w = maxRobustAssortmentValue r past v normKind eta (assortmentsContaining i0)) ∧
      sSup ((F.c ⬝ᵥ ·) '' F.feasibleSet) =
        maxRobustAssortmentValue r past v normKind eta (assortmentsContaining i0) := by
  classical
  have hBinCard : Fintype.card {i : α // i ≠ i0} = n := by
    have h1 := Fintype.card_subtype_compl (fun i : α ↦ i = i0)
    rw [Fintype.card_subtype_eq i0, hcard] at h1
    calc
      Fintype.card {i : α // i ≠ i0} = Fintype.card {i : α // ¬ i = i0} :=
        Fintype.card_congr (Equiv.refl _)
      _ = n := by omega
  let eBin : {i : α // i ≠ i0} ≃ Fin n := Fintype.equivFinOfCardEq hBinCard
  let nCont := Fintype.card (MilpContIdx r past)
  let nCons := Fintype.card (MilpRowIdx r past i0)
  let eCont := Fintype.equivFin (MilpContIdx r past)
  let eRow := Fintype.equivFin (MilpRowIdx r past i0)
  let A0 : Matrix (MilpRowIdx r past i0) (MilpContIdx r past ⊕ {i : α // i ≠ i0}) ℝ :=
    Matrix.of fun row ↦ match row with
      | .inl j => fun col ↦ match col with | .inr j' => if j' = j then -1 else 0 | _ => 0
      | .inr (.inl j) => fun col ↦ match col with | .inr j' => if j' = j then 1 else 0 | _ => 0
      | .inr (.inr (.inl x)) => fun col ↦ match col with
          | .inl (.inl p) => if p.1 = (x.1.1, x.1.2.1) then 1 else 0
          | .inl (.inr (.inl x')) => if x.1.1.val + 1 < M ∧ x' = x then -1 else 0
          | .inl (.inr (.inr (.inl x'))) => if 0 < x.1.1.val ∧ x' = x then -1 else 0
          | .inl (.inr (.inr (.inr (.inl (.inl .unit))))) =>
              if x.1.1.val = M - 1 then 1 else 0
          | .inr j => -penaltyCoeff r past rMax x.1 j.1
          | _ => 0
      | .inr (.inr (.inr (.inl e))) => fun col ↦ match col with
          | .inl (.inr (.inl x')) => if x'.1 = e.1.1 then 1 else 0
          | .inl (.inr (.inr (.inl x'))) => if x'.1 = e.1.2 then 1 else 0
          | _ => 0
      | .inr (.inr (.inr (.inr (.inl .unit)))) => fun col ↦ match normKind, col with
          | .l1, .inl (.inr (.inr (.inr (.inl (.inr .unit))))) => -1
          | _, _ => 0
      | .inr (.inr (.inr (.inr (.inr (.inl p))))) => fun col ↦ match normKind, col with
          | .l1, .inl (.inl p') => if p' = p then -1 else 0
          | .l1, .inl (.inr (.inr (.inr (.inl (.inr .unit))))) => -1
          | _, _ => 0
      | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => fun col ↦
          match normKind, col with
          | .l1, .inl (.inl p') => if p' = p then 1 else 0
          | .l1, .inl (.inr (.inr (.inr (.inl (.inr .unit))))) => -1
          | _, _ => 0
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))) => fun col ↦ match normKind,
        col with
          | .lInf, .inl (.inr (.inr (.inr (.inr p')))) => if p' = p then -1 else 0
          | _, _ => 0
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))) => fun col ↦
          match normKind, col with
          | .lInf, .inl (.inl p') => if p' = p then -1 else 0
          | .lInf, .inl (.inr (.inr (.inr (.inr p')))) => if p' = p then -1 else 0
          | _, _ => 0
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))))) => fun col ↦
          match normKind, col with
          | .lInf, .inl (.inl p') => if p' = p then 1 else 0
          | .lInf, .inl (.inr (.inr (.inr (.inr p')))) => if p' = p then -1 else 0
          | _, _ => 0
  let b0 : MilpRowIdx r past i0 → ℝ
    | .inr (.inl _) => 1
    | .inr (.inr (.inl x)) =>
        (if x.1.1.val = M - 1 then x.1.2.2 else 0) +
          penaltyCoeff r past rMax x.1 i0 +
          ∑ j ∈ freshAssortmentBlock past x.1.1, if r j = x.1.2.2 then rMax else 0
    | _ => 0
  let c0 : MilpContIdx r past ⊕ {i : α // i ≠ i0} → ℝ
    | .inl (.inl p) => v p.1.1 p.1.2
    | .inl (.inr (.inr (.inr (.inl (.inl .unit))))) => 1
    | .inl (.inr (.inr (.inr (.inl (.inr .unit))))) =>
        match normKind with | .l1 => -eta | .lInf => 0
    | .inl (.inr (.inr (.inr (.inr _)))) =>
        match normKind with | .l1 => 0 | .lInf => -eta
    | _ => 0
  let eCol : Fin nCont ⊕ Fin n ≃ MilpContIdx r past ⊕ {i : α // i ≠ i0} :=
    Equiv.sumCongr eCont.symm eBin.symm
  let F : MixedBinaryLinearForm n nCont nCons :=
    { A := A0.submatrix eRow.symm eCol
      b := b0 ∘ eRow.symm
      c := c0 ∘ eCol }
  have hContBound : nCont ≤ 2 * M * (n + 1) ^ 2 + 2 * M * (n + 1) + 2 := by
    have hP := card_activePastPairs_le past
    have hV := card_nestedRevenueStateVertices_le r past
    rw [hcard] at hP hV
    dsimp [nCont, MilpContIdx]
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_unique]
    linarith
  have hConsBound :
      nCons ≤ M * (n + 1) ^ 4 + M * (n + 1) ^ 2 + 5 * M * (n + 1) + 2 * n + 1 := by
    have hP := card_activePastPairs_le past
    have hV := card_nestedRevenueStateVertices_le r past
    have hE := card_nestedRevenueStateEdges_le r past
    rw [hcard] at hP hV hE
    dsimp [nCons, MilpRowIdx]
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_unique, hBinCard]
    linarith
  have hrow_eval : ∀ (row : MilpRowIdx r past i0)
      (w : MilpContIdx r past ⊕ {i : α // i ≠ i0} → ℝ),
      (A0 *ᵥ w) row = match row with
      | .inl j => -w (.inr j)
      | .inr (.inl j) => w (.inr j)
      | .inr (.inr (.inl x)) =>
          w (.inl (.inl ⟨(x.1.1, x.1.2.1), mem_activePastPairs.mpr
            (mem_nestedRevenueStateVertices.mp x.2).1⟩)) -
          (if x.1.1.val + 1 < M then w (.inl (.inr (.inl x))) else 0) -
          (if 0 < x.1.1.val then w (.inl (.inr (.inr (.inl x)))) else 0) +
          (if x.1.1.val = M - 1 then w (.inl (.inr (.inr (.inr (.inl (.inl .unit)))))) else 0) -
          ∑ j : {i : α // i ≠ i0}, penaltyCoeff r past rMax x.1 j.1 * w (.inr j)
      | .inr (.inr (.inr (.inl e))) =>
          w (.inl (.inr (.inl ⟨e.1.1, (mem_nestedRevenueStateEdges.mp e.2).1⟩))) +
          w (.inl (.inr (.inr (.inl ⟨e.1.2, (mem_nestedRevenueStateEdges.mp e.2).2.1⟩))))
      | .inr (.inr (.inr (.inr (.inl .unit)))) =>
          match normKind with
          | .l1 => -w (.inl (.inr (.inr (.inr (.inl (.inr .unit))))))
          | .lInf => 0
      | .inr (.inr (.inr (.inr (.inr (.inl p))))) =>
          match normKind with
          | .l1 => -w (.inl (.inl p)) - w (.inl (.inr (.inr (.inr (.inl (.inr .unit))))))
          | .lInf => 0
      | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) =>
          match normKind with
          | .l1 => w (.inl (.inl p)) - w (.inl (.inr (.inr (.inr (.inl (.inr .unit))))))
          | .lInf => 0
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))) =>
          match normKind with
          | .l1 => 0
          | .lInf => -w (.inl (.inr (.inr (.inr (.inr p)))))
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))) =>
          match normKind with
          | .l1 => 0
          | .lInf => -w (.inl (.inl p)) - w (.inl (.inr (.inr (.inr (.inr p)))))
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))))) =>
          match normKind with
          | .l1 => 0
          | .lInf => w (.inl (.inl p)) - w (.inl (.inr (.inr (.inr (.inr p))))) := by
    intro row w
    rcases row with j | j | x | e | u | p | p | p | p | p
    · simp only [Matrix.mulVec, dotProduct, A0, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single j] <;> [simp; (intro j' _ hne; simp [hne]);
        (intro hnot; exact absurd (Finset.mem_univ _) hnot)]
    · simp only [Matrix.mulVec, dotProduct, A0, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single j] <;> [simp; (intro j' _ hne; simp [hne]);
        (intro hnot; exact absurd (Finset.mem_univ _) hnot)]
    · simp only [Matrix.mulVec, dotProduct, A0, Matrix.of_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, zero_mul, Finset.sum_const_zero, add_zero]
      have hp : (∑ p : PIdx past,
          (if p.1 = (x.1.1, x.1.2.1) then (1 : ℝ) else 0) * w (.inl (.inl p))) =
          w (.inl (.inl ⟨(x.1.1, x.1.2.1), mem_activePastPairs.mpr
            (mem_nestedRevenueStateVertices.mp x.2).1⟩)) := by
        rw [Finset.sum_eq_single ⟨(x.1.1, x.1.2.1),
          mem_activePastPairs.mpr (mem_nestedRevenueStateVertices.mp x.2).1⟩]
        · simp
        · intro p _ hne
          have hnot : p.1 ≠ (x.1.1, x.1.2.1) := fun h ↦ hne (Subtype.ext h)
          simp [hnot]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hβ : (∑ x' : VIdx r past,
          (if x.1.1.val + 1 < M ∧ x' = x then (-1 : ℝ) else 0) *
            w (.inl (.inr (.inl x')))) =
          -(if x.1.1.val + 1 < M then w (.inl (.inr (.inl x))) else 0) := by
        rw [Finset.sum_eq_single x]
        · by_cases h1 : x.1.1.val + 1 < M <;> simp [h1]
        · intro x' _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hγ : (∑ x' : VIdx r past,
          (if 0 < x.1.1.val ∧ x' = x then (-1 : ℝ) else 0) *
            w (.inl (.inr (.inr (.inl x'))))) =
          -(if 0 < x.1.1.val then w (.inl (.inr (.inr (.inl x)))) else 0) := by
        rw [Finset.sum_eq_single x]
        · by_cases h1 : 0 < x.1.1.val <;> simp [h1]
        · intro x' _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hμ : (if x.1.1.val = M - 1 then (1 : ℝ) else 0) *
            w (.inl (.inr (.inr (.inr (.inl (.inl .unit)))))) =
          if x.1.1.val = M - 1 then w (.inl (.inr (.inr (.inr (.inl (.inl .unit)))))) else 0 := by
        split_ifs <;> simp
      have hx_pen : (∑ j : {i : α // i ≠ i0},
          (-penaltyCoeff r past rMax x.1 j.1) * w (.inr j)) =
          -∑ j : {i : α // i ≠ i0}, penaltyCoeff r past rMax x.1 j.1 * w (.inr j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hp, hβ, hγ, hμ, hx_pen]; ring
    · have he := mem_nestedRevenueStateEdges.mp e.2
      simp only [Matrix.mulVec, dotProduct, A0, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, zero_add, add_zero]
      have hβ : (∑ x' : VIdx r past,
          (if x'.1 = e.1.1 then (1 : ℝ) else 0) * w (.inl (.inr (.inl x')))) =
          w (.inl (.inr (.inl ⟨e.1.1, he.1⟩))) := by
        rw [Finset.sum_eq_single ⟨e.1.1, he.1⟩]
        · simp
        · intro x' _ hne
          have hnot : x'.1 ≠ e.1.1 := fun h ↦ hne (Subtype.ext h)
          simp [hnot]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hγ : (∑ x' : VIdx r past,
          (if x'.1 = e.1.2 then (1 : ℝ) else 0) * w (.inl (.inr (.inr (.inl x'))))) =
          w (.inl (.inr (.inr (.inl ⟨e.1.2, he.2.1⟩)))) := by
        rw [Finset.sum_eq_single ⟨e.1.2, he.2.1⟩]
        · simp
        · intro x' _ hne
          have hnot : x'.1 ≠ e.1.2 := fun h ↦ hne (Subtype.ext h)
          simp [hnot]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hβ, hγ]
    · cases u
      cases normKind
      · simp only [Matrix.mulVec, dotProduct, A0, Matrix.of_apply, Fintype.sum_sum_type,
          Fintype.sum_unique, zero_mul, Finset.sum_const_zero, zero_add, add_zero, neg_one_mul]
      · simp only [Matrix.mulVec, dotProduct, A0, Matrix.of_apply, zero_mul, Finset.sum_const_zero]
    · cases normKind
      · simp only [Matrix.mulVec, dotProduct, A0, Matrix.of_apply, Fintype.sum_sum_type,
          Fintype.sum_unique, zero_mul, Finset.sum_const_zero, zero_add, add_zero, neg_one_mul]
        rw [Finset.sum_eq_single p] <;> [simp; (intro p' _ hne; simp [hne]);
          (intro hnot; exact absurd (Finset.mem_univ _) hnot)]
        ring
      · simp only [Matrix.mulVec, dotProduct, A0, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero]
    · cases normKind
      · simp only [Matrix.mulVec, dotProduct, A0, Matrix.of_apply, Fintype.sum_sum_type,
          Fintype.sum_unique, zero_mul, Finset.sum_const_zero, zero_add, add_zero, neg_one_mul]
        rw [Finset.sum_eq_single p] <;> [simp; (intro p' _ hne; simp [hne]);
          (intro hnot; exact absurd (Finset.mem_univ _) hnot)]
        ring
      · simp only [Matrix.mulVec, dotProduct, A0, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero]
    · cases normKind
      · simp only [Matrix.mulVec, dotProduct, A0, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero]
      · simp only [Matrix.mulVec, dotProduct, A0, Matrix.of_apply, Fintype.sum_sum_type,
          zero_mul, Finset.sum_const_zero, zero_add, add_zero]
        rw [Finset.sum_eq_single p] <;> [simp; (intro p' _ hne; simp [hne]);
          (intro hnot; exact absurd (Finset.mem_univ _) hnot)]
    · cases normKind
      · simp only [Matrix.mulVec, dotProduct, A0, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero]
      · simp only [Matrix.mulVec, dotProduct, A0, Matrix.of_apply, Fintype.sum_sum_type,
          zero_mul, Finset.sum_const_zero, zero_add, add_zero]
        rw [Finset.sum_eq_single p] <;> [skip; (intro p' _ hne; simp [hne]);
          (intro hnot; exact absurd (Finset.mem_univ _) hnot)]
        rw [Finset.sum_eq_single p] <;> [simp; (intro p' _ hne; simp [hne]);
          (intro hnot; exact absurd (Finset.mem_univ _) hnot)]
        ring
    · cases normKind
      · simp only [Matrix.mulVec, dotProduct, A0, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero]
      · simp only [Matrix.mulVec, dotProduct, A0, Matrix.of_apply, Fintype.sum_sum_type,
          zero_mul, Finset.sum_const_zero, zero_add, add_zero]
        rw [Finset.sum_eq_single p] <;> [skip; (intro p' _ hne; simp [hne]);
          (intro hnot; exact absurd (Finset.mem_univ _) hnot)]
        rw [Finset.sum_eq_single p] <;> [simp; (intro p' _ hne; simp [hne]);
          (intro hnot; exact absurd (Finset.mem_univ _) hnot)]
        ring
  have hc_eval : ∀ w : MilpContIdx r past ⊕ {i : α // i ≠ i0} → ℝ,
      c0 ⬝ᵥ w = penalizedFlowDualObj past v normKind eta
        (fun m i ↦ if h : (m, i) ∈ activePastPairs past then w (.inl (.inl ⟨(m, i), h⟩)) else 0)
        (w (.inl (.inr (.inr (.inr (.inl (.inl .unit)))))))
        (w (.inl (.inr (.inr (.inr (.inl (.inr .unit)))))))
        (fun m i ↦ if h : (m, i) ∈ activePastPairs past then
          w (.inl (.inr (.inr (.inr (.inr ⟨(m, i), h⟩))))) else 0) := by
    intro w
    simp only [dotProduct, c0, Fintype.sum_sum_type, Fintype.sum_unique, zero_mul,
      Finset.sum_const_zero, add_zero, one_mul]
    have hα_sum : (∑ p : PIdx past, v p.1.1 p.1.2 * w (.inl (.inl p))) =
        ∑ p ∈ activePastPairs past, v p.1 p.2 *
          (if h : p ∈ activePastPairs past then w (.inl (.inl ⟨p, h⟩)) else 0) := by
      rw [← Finset.sum_coe_sort (activePastPairs past)]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [dite_eq_left p.2]
    cases normKind
    · rw [penalizedFlowDualObj_l1, hα_sum]
      simp only [zero_mul, Finset.sum_const_zero, add_zero]; ring
    · rw [penalizedFlowDualObj_lInf, hα_sum]
      have hζ_sum : (∑ p : PIdx past, (-eta) * w (.inl (.inr (.inr (.inr (.inr p)))))) =
          -(eta * ∑ p ∈ activePastPairs past,
            if h : p ∈ activePastPairs past then
              w (.inl (.inr (.inr (.inr (.inr ⟨p, h⟩))))) else 0) := by
        rw [← Finset.sum_coe_sort (activePastPairs past), Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [dite_eq_left p.2]; ring
      rw [hζ_sum]; simp only [zero_mul, add_zero]; ring
  have hencode : ∀ {x : α → ℝ} {αv : Fin M → α → ℝ} {β γ : Fin M × α × ℝ → ℝ} {μ z : ℝ}
      {ζ : Fin M → α → ℝ},
      IsNestedRobustMILPFeasible r past i0 normKind rMax x αv β γ μ z ζ →
      ∃ w ∈ F.feasibleSet, F.c ⬝ᵥ w = penalizedFlowDualObj past v normKind eta αv μ z ζ := by
    intro x αv β γ μ z ζ ⟨hx_bin, hx_i0, hd⟩
    let w0 : MilpContIdx r past ⊕ {i : α // i ≠ i0} → ℝ
      | .inl (.inl p) => αv p.1.1 p.1.2
      | .inl (.inr (.inl xV)) => β xV.1
      | .inl (.inr (.inr (.inl xV))) => γ xV.1
      | .inl (.inr (.inr (.inr (.inl (.inl .unit))))) => μ
      | .inl (.inr (.inr (.inr (.inl (.inr .unit))))) => z
      | .inl (.inr (.inr (.inr (.inr p)))) => ζ p.1.1 p.1.2
      | .inr j => x j.1
    let w : Fin nCont ⊕ Fin n → ℝ := w0 ∘ eCol
    have hAw : F.A *ᵥ w ≤ F.b := fun rowIdx ↦ by
      have hrow_eq : (F.A *ᵥ w) rowIdx = (A0 *ᵥ w0) (eRow.symm rowIdx) := by
        simp only [F, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
        exact Equiv.sum_comp eCol fun c ↦ A0 (eRow.symm rowIdx) c * w0 c
      dsimp only [F]
      rw [hrow_eq, Function.comp_apply, hrow_eval]
      rcases eRow.symm rowIdx with j | j | xV | e | u | p | p | p | p | p
      · have ⟨h0, h1⟩ := Set.mem_Icc.mp (hx_bin j.1).mem_Icc; dsimp [w0, b0]; linarith
      · have ⟨h0, h1⟩ := Set.mem_Icc.mp (hx_bin j.1).mem_Icc; dsimp [w0, b0]; linarith
      · have hv := hd.1 xV.1 xV.2
        have hpen := nestedBigMPenalty_eq_const_add_sum r past rMax i0 hx_i0 xV.1
        dsimp [w0, b0]
        linarith
      · exact hd.2.1 e.1 e.2
      · cases u; cases normKind
        · simpa [w0, b0] using hd.2.2.1
        · simp [b0]
      · cases normKind
        · have h := (hd.2.2.2 p.1.1 p.1.2 (mem_activePastPairs.mp p.2)).1
          dsimp [w0, b0]; linarith
        · simp [b0]
      · cases normKind
        · have h := (hd.2.2.2 p.1.1 p.1.2 (mem_activePastPairs.mp p.2)).2
          dsimp [w0, b0]; linarith
        · simp [b0]
      · cases normKind
        · simp [b0]
        · have h := (hd.2.2 p.1.1 p.1.2 (mem_activePastPairs.mp p.2)).1
          dsimp [w0, b0]; linarith
      · cases normKind
        · simp [b0]
        · have h := (hd.2.2 p.1.1 p.1.2 (mem_activePastPairs.mp p.2)).2.1
          dsimp [w0, b0]; linarith
      · cases normKind
        · simp [b0]
        · have h := (hd.2.2 p.1.1 p.1.2 (mem_activePastPairs.mp p.2)).2.2
          dsimp [w0, b0]; linarith
    have hw_bin : ∀ j : Fin n, IsBinary (w (.inr j)) := fun j ↦ by
      dsimp [w, eCol, w0]; exact hx_bin (eBin.symm j).1
    have hcw : F.c ⬝ᵥ w = penalizedFlowDualObj past v normKind eta αv μ z ζ := by
      have hdot : F.c ⬝ᵥ w = c0 ⬝ᵥ w0 := by
        simp only [F, dotProduct]
        exact Equiv.sum_comp eCol fun c ↦ c0 c * w0 c
      rw [hdot, hc_eval w0]
      dsimp [w0]
      have hα_eq : (∑ p ∈ activePastPairs past, v p.1 p.2 *
            (if (p.1, p.2) ∈ activePastPairs past then αv p.1 p.2 else 0)) =
          ∑ p ∈ activePastPairs past, v p.1 p.2 * αv p.1 p.2 :=
        Finset.sum_congr rfl fun p hp ↦ by rw [ite_eq_left hp]
      have hζ_eq : (∑ p ∈ activePastPairs past,
            (if (p.1, p.2) ∈ activePastPairs past then ζ p.1 p.2 else 0)) =
          ∑ p ∈ activePastPairs past, ζ p.1 p.2 :=
        Finset.sum_congr rfl fun p hp ↦ by rw [ite_eq_left hp]
      cases normKind
      · simp only [penalizedFlowDualObj_l1]; rw [hα_eq]
      · simp only [penalizedFlowDualObj_lInf]; rw [hα_eq, hζ_eq]
    exact ⟨w, ⟨hAw, hw_bin⟩, hcw⟩
  have hdecode : ∀ w ∈ F.feasibleSet,
      ∃ x αv β γ μ z ζ,
        IsNestedRobustMILPFeasible r past i0 normKind rMax x αv β γ μ z ζ ∧
        F.c ⬝ᵥ w = penalizedFlowDualObj past v normKind eta αv μ z ζ := by
    rintro w ⟨hAw, hw_bin⟩
    let w0 : MilpContIdx r past ⊕ {i : α // i ≠ i0} → ℝ := w ∘ eCol.symm
    let x : α → ℝ := fun i ↦ if h : i = i0 then 1 else w0 (.inr ⟨i, h⟩)
    let αv : Fin M → α → ℝ := fun m i ↦
      if h : (m, i) ∈ activePastPairs past then w0 (.inl (.inl ⟨(m, i), h⟩)) else 0
    let β : Fin M × α × ℝ → ℝ := fun v ↦
      if h : v ∈ nestedRevenueStateVertices r past then w0 (.inl (.inr (.inl ⟨v, h⟩))) else 0
    let γ : Fin M × α × ℝ → ℝ := fun v ↦
      if h : v ∈ nestedRevenueStateVertices r past then
        w0 (.inl (.inr (.inr (.inl ⟨v, h⟩)))) else 0
    let μ : ℝ := w0 (.inl (.inr (.inr (.inr (.inl (.inl .unit))))))
    let z : ℝ := w0 (.inl (.inr (.inr (.inr (.inl (.inr .unit))))))
    let ζ : Fin M → α → ℝ := fun m i ↦
      if h : (m, i) ∈ activePastPairs past then
        w0 (.inl (.inr (.inr (.inr (.inr ⟨(m, i), h⟩))))) else 0
    have hx_bin : IsBinaryVec x := fun i ↦ by
      dsimp [x]
      split_ifs with h
      · exact isBinary_one
      · have hbin := hw_bin (eBin ⟨i, h⟩)
        simpa [w0, eCol] using hbin
    have hx_i0 : x i0 = 1 := by simp [x]
    have hA0w0 : ∀ row : MilpRowIdx r past i0, (A0 *ᵥ w0) row ≤ b0 row := fun row ↦ by
      have hle := hAw (eRow row)
      have hrow_eq : (F.A *ᵥ w) (eRow row) = (A0 *ᵥ w0) row := by
        calc
          (F.A *ᵥ w) (eRow row) = ∑ c : Fin nCont ⊕ Fin n, A0 row (eCol c) * w c := by
            simp only [F, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.symm_apply_apply]
          _ = ∑ c : Fin nCont ⊕ Fin n, A0 row (eCol c) * w0 (eCol c) := by
            refine Finset.sum_congr rfl fun c _ ↦ by dsimp [w0]; rw [Equiv.symm_apply_apply]
          _ = (A0 *ᵥ w0) row := Equiv.sum_comp eCol fun c ↦ A0 row c * w0 c
      rw [hrow_eq] at hle
      simpa [F] using hle
    have hd : IsPenalizedFlowDualFeasible r past normKind (nestedBigMPenalty r past rMax x)
        αv β γ μ z ζ := by
      rw [isPenalizedFlowDualFeasible_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro xv hxv
        have hle := hA0w0 (.inr (.inr (.inl ⟨xv, hxv⟩)))
        rw [hrow_eval] at hle
        have hpen := nestedBigMPenalty_eq_const_add_sum r past rMax i0 hx_i0 xv
        have hsum_x : (∑ j : {i : α // i ≠ i0}, penaltyCoeff r past rMax xv j.1 * x j.1) =
            ∑ j : {i : α // i ≠ i0}, penaltyCoeff r past rMax xv j.1 * w0 (.inr j) :=
          Finset.sum_congr rfl fun j _ ↦ by simp [x, j.2]
        have hα_eq : αv xv.1 xv.2.1 = w0 (.inl (.inl ⟨(xv.1, xv.2.1),
            mem_activePastPairs.mpr (mem_nestedRevenueStateVertices.mp hxv).1⟩)) :=
          dite_eq_left (mem_activePastPairs.mpr (mem_nestedRevenueStateVertices.mp hxv).1)
        have hβ_eq : (if xv.1.val + 1 < M then β xv else 0) =
            if xv.1.val + 1 < M then w0 (.inl (.inr (.inl ⟨xv, hxv⟩))) else 0 := by
          split_ifs <;> [exact dite_eq_left hxv; rfl]
        have hγ_eq : (if 0 < xv.1.val then γ xv else 0) =
            if 0 < xv.1.val then w0 (.inl (.inr (.inr (.inl ⟨xv, hxv⟩)))) else 0 := by
          split_ifs <;> [exact dite_eq_left hxv; rfl]
        rw [hα_eq, hβ_eq, hγ_eq, hpen, hsum_x]
        dsimp [b0, μ] at hle ⊢
        linarith
      · intro e he
        have hle := hA0w0 (.inr (.inr (.inr (.inl ⟨e, he⟩))))
        rw [hrow_eval] at hle
        have he' := mem_nestedRevenueStateEdges.mp he
        have hβ_eq : β e.1 = w0 (.inl (.inr (.inl ⟨e.1, he'.1⟩))) := dite_eq_left he'.1
        have hγ_eq : γ e.2 = w0 (.inl (.inr (.inr (.inl ⟨e.2, he'.2.1⟩)))) :=
          dite_eq_left he'.2.1
        rw [hβ_eq, hγ_eq]
        simpa [b0] using hle
      · cases normKind
        · refine ⟨?_, fun m i hi ↦ ⟨?_, ?_⟩⟩
          · have hle := hA0w0 (.inr (.inr (.inr (.inr (.inl .unit)))))
            rw [hrow_eval] at hle; dsimp [b0, z] at hle ⊢; linarith
          · have hle := hA0w0 (.inr (.inr (.inr (.inr (.inr (.inl
              ⟨(m, i), mem_activePastPairs.mpr hi⟩))))))
            rw [hrow_eval] at hle
            have hα : αv m i = w0 (.inl (.inl ⟨(m, i), mem_activePastPairs.mpr hi⟩)) :=
              dite_eq_left (mem_activePastPairs.mpr hi)
            dsimp [b0, z] at hle ⊢; linarith
          · have hle := hA0w0 (.inr (.inr (.inr (.inr (.inr (.inr (.inl
              ⟨(m, i), mem_activePastPairs.mpr hi⟩)))))))
            rw [hrow_eval] at hle
            have hα : αv m i = w0 (.inl (.inl ⟨(m, i), mem_activePastPairs.mpr hi⟩)) :=
              dite_eq_left (mem_activePastPairs.mpr hi)
            dsimp [b0, z] at hle ⊢; linarith
        · intro m i hi
          let p : PIdx past := ⟨(m, i), mem_activePastPairs.mpr hi⟩
          have h1 := hA0w0 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))))
          have h2 := hA0w0 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))))
          have h3 := hA0w0 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))))))
          rw [hrow_eval] at h1 h2 h3
          have hα : αv m i = w0 (.inl (.inl p)) := dite_eq_left p.2
          have hζ : ζ m i = w0 (.inl (.inr (.inr (.inr (.inr p))))) := dite_eq_left p.2
          dsimp [b0] at h1 h2 h3
          exact ⟨by linarith, by linarith, by linarith⟩
    have hdot : F.c ⬝ᵥ w = penalizedFlowDualObj past v normKind eta αv μ z ζ := by
      have h1 : F.c ⬝ᵥ w = c0 ⬝ᵥ w0 := by
        calc
          F.c ⬝ᵥ w = ∑ c : Fin nCont ⊕ Fin n, c0 (eCol c) * w c := by
            simp only [F, dotProduct]; rfl
          _ = ∑ c : Fin nCont ⊕ Fin n, c0 (eCol c) * w0 (eCol c) := by
            refine Finset.sum_congr rfl fun c _ ↦ by dsimp [w0]; rw [Equiv.symm_apply_apply]
          _ = c0 ⬝ᵥ w0 := Equiv.sum_comp eCol fun c ↦ c0 c * w0 c
      rw [h1, hc_eval w0]
    exact ⟨x, αv, β, γ, μ, z, ζ, ⟨hx_bin, hx_i0, hd⟩, hdot⟩
  obtain ⟨xStar, αvStar, βStar, γStar, μStar, zStar, ζStar, hfeasStar, hobjStar⟩ :=
    exists_isNestedRobustMILPFeasible_eq_maxRobustAssortmentValue hr_inj hr_nonneg hr_le hnest
      hpast0 hpast_univ hU
  obtain ⟨wStar, hwStar_mem, hwStar_obj⟩ := hencode hfeasStar
  have hGreatest : IsGreatest ((F.c ⬝ᵥ ·) '' F.feasibleSet)
      (maxRobustAssortmentValue r past v normKind eta (assortmentsContaining i0)) := by
    refine ⟨⟨wStar, hwStar_mem, hwStar_obj.trans hobjStar⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, αv, β, γ, μ, z, ζ, hfeas, hobj⟩ := hdecode w hw
    dsimp only
    rw [hobj]
    exact isNestedRobustMILPFeasible_le_maxRobustAssortmentValue hr_inj hnest
      hpast0 hpast_univ hU hfeas
  exact ⟨nCont, nCons, F, hContBound, hConsBound, ⟨wStar, hwStar_mem⟩,
    ⟨wStar, hwStar_mem, hwStar_obj.trans hobjStar⟩, hGreatest.csSup_eq⟩

end PolySizeMILP

/-! ### 4. Positive and Negative `Fin 2` Witness -/

section Witnesses

/-- Positive and negative `Fin 2` witness for `IsNestedRobustMILPFeasible`: on `r = ![0, 1]`,
`past = ![{0}, {0, 1}]` (`v = ![1, 0]` at stage `0`, `![1/2, 1/2]` at stage `1`), `1/2` is attained
both as `maxRobustAssortmentValue` and as an `IsNestedRobustZeroMILPFeasible` objective, while
`x 0 = 0` violates `IsNestedRobustZeroMILPFeasible`. -/
theorem nestedRobustMILP_fin2_witness :
    let r : Fin 2 → ℝ := ![0, 1]
    let past : Fin 2 → Finset (Fin 2) := ![{0}, {0, 1}]
    let lam₀ : Equiv.Perm (Fin 2) → ℝ := fun σ ↦ if σ = 1 then 1 / 2 else 1 / 2
    let v : Fin 2 → Fin 2 → ℝ := fun m i ↦ rankingChoiceProb lam₀ (past m) i
    (∃ x αv β γ μ z ζ,
      IsNestedRobustMILPFeasible r past 0 .l1 1 x αv β γ μ z ζ ∧
      penalizedFlowDualObj past v .l1 0 αv μ z ζ =
        maxRobustAssortmentValue r past v .l1 0 (assortmentsContaining 0)) ∧
    (∃ x αv β γ,
      IsNestedRobustZeroMILPFeasible r past 0 1 x αv β γ ∧
      penalizedFlowDualZeroObj past v αv =
        maxRobustAssortmentValue r past v .l1 0 (assortmentsContaining 0)) ∧
    (¬ ∃ αv β γ, IsNestedRobustZeroMILPFeasible r past 0 1 (fun _ ↦ 0) αv β γ) := by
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
  refine ⟨exists_isNestedRobustMILPFeasible_eq_maxRobustAssortmentValue
      hr_inj hr_nonneg hr_le hnest hpast0 hpast_univ hU,
    exists_isNestedRobustZeroMILPFeasible_eq_maxRobustAssortmentValue
      hr_inj hr_nonneg hr_le hnest hpast0 hpast_univ hU, ?_⟩
  rintro ⟨_, _, _, _, hzero, _⟩
  norm_num at hzero

end Witnesses

end Optimization
