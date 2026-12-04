/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Robust.NestedAssortmentMILP

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Big-M Linearization, Polynomial DAG Bounds, and Dual LP Definitions for Nested Assortment Flows

This module provides the big-M indicator penalty, blocked-vertex linearization, polynomial DAG
cardinality bounds, and dual linear-programming formulations for compact reformulations of
data-driven robust assortment optimization under nested historical assortments:

1. **Big-M indicator penalty and blocked-vertex linearization (`Optimization.assortmentIndicator`,
   `Optimization.nestedBigMPenalty`, `Optimization.nestedBigMPenalty_nonneg`,
   `Optimization.nestedBigMPenalty_ge_of_mem_blocked`,
   `Optimization.nestedBigMPenalty_eq_zero_of_notMem_blocked`,
   `Optimization.g_eq_zero_on_blocked_iff_linear_bounds`)**: explicit affine-in-`x` big-M penalty
   vanishing on unblocked state vertices and lower-bounded by `rMax` on blocked vertices, together
   with the exact linear bound characterization of zero flow on blocked vertices.
2. **Polynomial DAG cardinality bounds (`Optimization.card_nestedRevenueStateLayer_le`,
   `Optimization.card_nestedRevenueStateLayer_le_fintype`,
   `Optimization.card_nestedRevenueStateVertices_le`,
   `Optimization.card_nestedRevenueStateEdges_le`)**: closed-form `O(M |α|²)` vertex and
   `O(M |α|⁴)` edge bounds for the layered revenue-state DAG.
3. **Penalized layered-flow dual definitions (`Optimization.IsPenalizedFlowDualFeasible`,
   `Optimization.penalizedFlowDualObj`, `Optimization.IsPenalizedFlowDualZeroFeasible`,
   `Optimization.penalizedFlowDualZeroObj`)**: dual feasibility predicates and objectives under
   both general `ℓ₁`/`ℓ∞` error norms and simplified zero-tolerance (`η = 0`) models.
4. **Concrete `Fin 2` witnesses (`Optimization.nestedBigMPenalty_fin2_witness`,
   `Optimization.isPenalizedFlowDualZeroFeasible_fin2_witness`,
   `Optimization.isPenalizedFlowDualFeasible_fin2_witness`)**: explicit positive and negative
   witnesses for `nestedBigMPenalty`, `IsPenalizedFlowDualZeroFeasible`, and
   `IsPenalizedFlowDualFeasible`.

## Verification

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators

namespace Optimization

open ProbabilityTheory

/-! ### 1. Big-M Indicator Penalty and Blocked-Vertex Linearization -/

section BigMPenalty

variable {α : Type*} [DecidableEq α] {M : ℕ}

/-- Real-valued `{0, 1}` indicator vector of an assortment `S : Finset α`. -/
@[expose]
def assortmentIndicator (S : Finset α) (i : α) : ℝ :=
  if i ∈ S then 1 else 0

/-- Definitional unfolding of `Optimization.assortmentIndicator`. -/
theorem assortmentIndicator_def (S : Finset α) :
    assortmentIndicator S = fun i ↦ if i ∈ S then 1 else 0 :=
  rfl

/-- Pointwise evaluation of `Optimization.assortmentIndicator`. -/
@[simp, grind =]
theorem assortmentIndicator_apply (S : Finset α) (i : α) :
    assortmentIndicator S i = if i ∈ S then 1 else 0 :=
  rfl

/-- Membership in `S` holds iff `assortmentIndicator S i = 1`. -/
theorem mem_iff_assortmentIndicator_eq_one {S : Finset α} {i : α} :
    i ∈ S ↔ assortmentIndicator S i = 1 := by
  by_cases hi : i ∈ S <;> simp [hi]

/-- Non-membership in `S` holds iff `assortmentIndicator S i = 0`. -/
theorem notMem_iff_assortmentIndicator_eq_zero {S : Finset α} {i : α} :
    i ∉ S ↔ assortmentIndicator S i = 0 := by
  by_cases hi : i ∈ S <;> simp [hi]

/-- Affine-in-`x` big-M penalty weight on state vertex `v = (m, i, κ)` penalizing states
inconsistent with the binary assortment choice vector `x : α → ℝ`. -/
@[expose]
noncomputable def nestedBigMPenalty (r : α → ℝ) (past : Fin M → Finset α) (rMax : ℝ)
    (x : α → ℝ) (v : Fin M × α × ℝ) : ℝ := by
  classical
  exact
    (if v.2.1 ∈ freshAssortmentBlock past v.1 ∧ v.2.2 ≠ r v.2.1 then rMax * x v.2.1 else 0) +
    (if v.2.1 ∉ freshAssortmentBlock past v.1 ∧
        v.2.2 ∈ (freshAssortmentBlock past v.1).image r then rMax * x v.2.1 else 0) +
    ∑ j ∈ freshAssortmentBlock past v.1, if v.2.2 = r j then rMax * (1 - x j) else 0

/-- Definitional unfolding of `Optimization.nestedBigMPenalty`. -/
theorem nestedBigMPenalty_def (r : α → ℝ) (past : Fin M → Finset α) (rMax : ℝ)
    (x : α → ℝ) (v : Fin M × α × ℝ) :
    nestedBigMPenalty r past rMax x v =
      (if v.2.1 ∈ freshAssortmentBlock past v.1 ∧ v.2.2 ≠ r v.2.1 then rMax * x v.2.1 else 0) +
      (if v.2.1 ∉ freshAssortmentBlock past v.1 ∧
          v.2.2 ∈ (freshAssortmentBlock past v.1).image r then rMax * x v.2.1 else 0) +
      ∑ j ∈ freshAssortmentBlock past v.1, if v.2.2 = r j then rMax * (1 - x j) else 0 := by
  classical
  rfl

/-- Nonnegativity of `nestedBigMPenalty` whenever `0 ≤ rMax` and `x` takes values in `[0, 1]`. -/
theorem nestedBigMPenalty_nonneg {r : α → ℝ} {past : Fin M → Finset α} {rMax : ℝ}
    {x : α → ℝ} (hrMax : 0 ≤ rMax) (hx : ∀ a, 0 ≤ x a ∧ x a ≤ 1) (v : Fin M × α × ℝ) :
    0 ≤ nestedBigMPenalty r past rMax x v := by
  classical
  rw [nestedBigMPenalty_def]
  have h1 : 0 ≤ if v.2.1 ∈ freshAssortmentBlock past v.1 ∧ v.2.2 ≠ r v.2.1 then
      rMax * x v.2.1 else 0 := by
    split_ifs
    · exact mul_nonneg hrMax (hx v.2.1).1
    · exact le_rfl
  have h2 : 0 ≤ if v.2.1 ∉ freshAssortmentBlock past v.1 ∧
      v.2.2 ∈ (freshAssortmentBlock past v.1).image r then rMax * x v.2.1 else 0 := by
    split_ifs
    · exact mul_nonneg hrMax (hx v.2.1).1
    · exact le_rfl
  have h3 : 0 ≤ ∑ j ∈ freshAssortmentBlock past v.1,
      if v.2.2 = r j then rMax * (1 - x j) else 0 := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · exact mul_nonneg hrMax (sub_nonneg.mpr (hx j).2)
    · exact le_rfl
  linarith

/-- On every blocked vertex `v ∈ nestedRevenueBlockedVertices r past S`, the big-M penalty
evaluated at `assortmentIndicator S` is at least `rMax` (for `0 ≤ rMax`). -/
theorem nestedBigMPenalty_ge_of_mem_blocked {r : α → ℝ} {past : Fin M → Finset α}
    {rMax : ℝ} {S : Finset α} {v : Fin M × α × ℝ} (hrMax : 0 ≤ rMax)
    (hv : v ∈ nestedRevenueBlockedVertices r past S) :
    rMax ≤ nestedBigMPenalty r past rMax (assortmentIndicator S) v := by
  classical
  rw [nestedBigMPenalty_def]
  have hx0 : ∀ a, 0 ≤ assortmentIndicator S a := fun a ↦ by
    by_cases ha : a ∈ S <;> simp [ha]
  have hx1 : ∀ a, assortmentIndicator S a ≤ 1 := fun a ↦ by
    by_cases ha : a ∈ S <;> simp [ha]
  have h1_nonneg : 0 ≤ if v.2.1 ∈ freshAssortmentBlock past v.1 ∧ v.2.2 ≠ r v.2.1 then
      rMax * assortmentIndicator S v.2.1 else 0 := by
    split_ifs
    · exact mul_nonneg hrMax (hx0 v.2.1)
    · exact le_rfl
  have h2_nonneg : 0 ≤ if v.2.1 ∉ freshAssortmentBlock past v.1 ∧
      v.2.2 ∈ (freshAssortmentBlock past v.1).image r then
      rMax * assortmentIndicator S v.2.1 else 0 := by
    split_ifs
    · exact mul_nonneg hrMax (hx0 v.2.1)
    · exact le_rfl
  have h3_term_nonneg : ∀ j ∈ freshAssortmentBlock past v.1,
      0 ≤ if v.2.2 = r j then rMax * (1 - assortmentIndicator S j) else 0 := by
    intro j _
    split_ifs
    · exact mul_nonneg hrMax (sub_nonneg.mpr (hx1 j))
    · exact le_rfl
  have h3_nonneg : 0 ≤ ∑ j ∈ freshAssortmentBlock past v.1,
      if v.2.2 = r j then rMax * (1 - assortmentIndicator S j) else 0 :=
    Finset.sum_nonneg h3_term_nonneg
  rcases (mem_nestedRevenueBlockedVertices.mp hv).2 with
    ⟨hiS, hiB, hne⟩ | ⟨hiS, hiB, him⟩ | him
  · have h1 : (if v.2.1 ∈ freshAssortmentBlock past v.1 ∧ v.2.2 ≠ r v.2.1 then
        rMax * assortmentIndicator S v.2.1 else 0) = rMax := by
      simp [hiB, hne, hiS]
    linarith
  · have h2 : (if v.2.1 ∉ freshAssortmentBlock past v.1 ∧
        v.2.2 ∈ (freshAssortmentBlock past v.1).image r then
        rMax * assortmentIndicator S v.2.1 else 0) = rMax := by
      simp [hiB, him, hiS]
    linarith
  · obtain ⟨j, hjBS, hrj⟩ := Finset.mem_image.mp him
    obtain ⟨hjB, hjS⟩ := Finset.mem_sdiff.mp hjBS
    have hsingle : rMax ≤ ∑ k ∈ freshAssortmentBlock past v.1,
        if v.2.2 = r k then rMax * (1 - assortmentIndicator S k) else 0 := by
      calc
        rMax = if v.2.2 = r j then rMax * (1 - assortmentIndicator S j) else 0 := by
          simp [hrj.symm, hjS]
        _ ≤ ∑ k ∈ freshAssortmentBlock past v.1,
            if v.2.2 = r k then rMax * (1 - assortmentIndicator S k) else 0 :=
          Finset.single_le_sum h3_term_nonneg hjB
    linarith

/-- On every unblocked state vertex `v ∈ nestedRevenueStateVertices r past`, the big-M penalty
evaluated at `assortmentIndicator S` vanishes identically. -/
theorem nestedBigMPenalty_eq_zero_of_notMem_blocked {r : α → ℝ} {past : Fin M → Finset α}
    {rMax : ℝ} {S : Finset α} {v : Fin M × α × ℝ}
    (hv : v ∈ nestedRevenueStateVertices r past)
    (hnb : v ∉ nestedRevenueBlockedVertices r past S) :
    nestedBigMPenalty r past rMax (assortmentIndicator S) v = 0 := by
  classical
  rw [nestedBigMPenalty_def]
  have h1 : (if v.2.1 ∈ freshAssortmentBlock past v.1 ∧ v.2.2 ≠ r v.2.1 then
      rMax * assortmentIndicator S v.2.1 else 0) = 0 := by
    split_ifs with h
    · have hiS : v.2.1 ∉ S := fun hiS ↦
        hnb (mem_nestedRevenueBlockedVertices.mpr ⟨hv, Or.inl ⟨hiS, h.1, h.2⟩⟩)
      simp [hiS]
    · rfl
  have h2 : (if v.2.1 ∉ freshAssortmentBlock past v.1 ∧
      v.2.2 ∈ (freshAssortmentBlock past v.1).image r then
      rMax * assortmentIndicator S v.2.1 else 0) = 0 := by
    split_ifs with h
    · have hiS : v.2.1 ∉ S := fun hiS ↦
        hnb (mem_nestedRevenueBlockedVertices.mpr ⟨hv, Or.inr (Or.inl ⟨hiS, h.1, h.2⟩)⟩)
      simp [hiS]
    · rfl
  have h3 : (∑ j ∈ freshAssortmentBlock past v.1,
      if v.2.2 = r j then rMax * (1 - assortmentIndicator S j) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hjB ↦ ?_
    split_ifs with h
    · have hjS : j ∈ S := by
        by_contra hjnotS
        exact hnb (mem_nestedRevenueBlockedVertices.mpr
          ⟨hv, Or.inr (Or.inr (Finset.mem_image.mpr
            ⟨j, Finset.mem_sdiff.mpr ⟨hjB, hjnotS⟩, h.symm⟩))⟩)
      simp [hjS]
    · rfl
  rw [h1, h2, h3]
  ring

/-- Exact linear-bound characterization of zero flow on blocked state vertices for `[0, 1]`-bounded
vertex flows `g` and `x = assortmentIndicator S`. -/
theorem g_eq_zero_on_blocked_iff_linear_bounds {r : α → ℝ} {past : Fin M → Finset α}
    {S : Finset α} {g : Fin M → α × ℝ → ℝ}
    (hg0 : ∀ m u, 0 ≤ g m u) (hg1 : ∀ m u, g m u ≤ 1) :
    (∀ v ∈ nestedRevenueBlockedVertices r past S, g v.1 v.2 = 0) ↔
      (∀ v ∈ nestedRevenueStateVertices r past,
        v.2.1 ∈ freshAssortmentBlock past v.1 → v.2.2 ≠ r v.2.1 →
          g v.1 v.2 ≤ 1 - assortmentIndicator S v.2.1) ∧
      (∀ v ∈ nestedRevenueStateVertices r past,
        v.2.1 ∉ freshAssortmentBlock past v.1 →
        v.2.2 ∈ (freshAssortmentBlock past v.1).image r →
          g v.1 v.2 ≤ 1 - assortmentIndicator S v.2.1) ∧
      (∀ v ∈ nestedRevenueStateVertices r past,
        ∀ j ∈ freshAssortmentBlock past v.1, v.2.2 = r j →
          g v.1 v.2 ≤ assortmentIndicator S j) := by
  classical
  constructor
  · intro hzero
    refine ⟨?_, ?_, ?_⟩
    · intro v hv hiB hne
      by_cases hiS : v.2.1 ∈ S
      · have hvb : v ∈ nestedRevenueBlockedVertices r past S :=
          mem_nestedRevenueBlockedVertices.mpr ⟨hv, Or.inl ⟨hiS, hiB, hne⟩⟩
        simp [hzero v hvb, hiS]
      · simp [hiS, hg1 v.1 v.2]
    · intro v hv hiB him
      by_cases hiS : v.2.1 ∈ S
      · have hvb : v ∈ nestedRevenueBlockedVertices r past S :=
          mem_nestedRevenueBlockedVertices.mpr ⟨hv, Or.inr (Or.inl ⟨hiS, hiB, him⟩)⟩
        simp [hzero v hvb, hiS]
      · simp [hiS, hg1 v.1 v.2]
    · intro v hv j hjB hkj
      by_cases hjS : j ∈ S
      · simp [hjS, hg1 v.1 v.2]
      · have hvb : v ∈ nestedRevenueBlockedVertices r past S :=
          mem_nestedRevenueBlockedVertices.mpr
            ⟨hv, Or.inr (Or.inr (Finset.mem_image.mpr
              ⟨j, Finset.mem_sdiff.mpr ⟨hjB, hjS⟩, hkj.symm⟩))⟩
        simp [hzero v hvb, hjS]
  · rintro ⟨h1, h2, h3⟩ v hvb
    obtain ⟨hv, hbad⟩ := mem_nestedRevenueBlockedVertices.mp hvb
    refine le_antisymm ?_ (hg0 v.1 v.2)
    rcases hbad with ⟨hiS, hiB, hne⟩ | ⟨hiS, hiB, him⟩ | him
    · have hle := h1 v hv hiB hne
      simpa [hiS] using hle
    · have hle := h2 v hv hiB him
      simpa [hiS] using hle
    · obtain ⟨j, hjBS, hrj⟩ := Finset.mem_image.mp him
      obtain ⟨hjB, hjS⟩ := Finset.mem_sdiff.mp hjBS
      have hle := h3 v hv j hjB hrj.symm
      simpa [hjS] using hle

end BigMPenalty

/-! ### 2. Polynomial Cardinality Bounds on the Layered Revenue-State DAG -/

section CardinalityBounds

variable {α : Type*} {M : ℕ}

/-- Each stage layer `nestedRevenueStateLayer r past m` has cardinality at most `(past m).card ^ 2`.
-/
theorem card_nestedRevenueStateLayer_le (r : α → ℝ) (past : Fin M → Finset α) (m : Fin M) :
    (nestedRevenueStateLayer r past m).card ≤ (past m).card ^ 2 := by
  classical
  rw [nestedRevenueStateLayer_def, Finset.card_product, sq]
  exact Nat.mul_le_mul_left _ Finset.card_image_le

/-- Each stage layer `nestedRevenueStateLayer r past m` has cardinality at most
`(Fintype.card α) ^ 2`. -/
theorem card_nestedRevenueStateLayer_le_fintype [Fintype α] (r : α → ℝ)
    (past : Fin M → Finset α) (m : Fin M) :
    (nestedRevenueStateLayer r past m).card ≤ (Fintype.card α) ^ 2 := by
  refine (card_nestedRevenueStateLayer_le r past m).trans ?_
  exact Nat.pow_le_pow_left (Finset.card_le_univ (past m)) 2

/-- The vertex set `nestedRevenueStateVertices r past` has cardinality at most
`M * (Fintype.card α) ^ 2`. -/
theorem card_nestedRevenueStateVertices_le [Fintype α] [DecidableEq α] (r : α → ℝ)
    (past : Fin M → Finset α) :
    (nestedRevenueStateVertices r past).card ≤ M * (Fintype.card α) ^ 2 := by
  classical
  rw [nestedRevenueStateVertices_def]
  calc
    (Finset.univ.biUnion fun m : Fin M ↦
        (nestedRevenueStateLayer r past m).image fun u ↦ (m, u.1, u.2)).card
      ≤ ∑ m : Fin M, ((nestedRevenueStateLayer r past m).image fun u ↦ (m, u.1, u.2)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ m : Fin M, (nestedRevenueStateLayer r past m).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ ≤ ∑ _m : Fin M, (Fintype.card α) ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ card_nestedRevenueStateLayer_le_fintype r past m
    _ = M * (Fintype.card α) ^ 2 := by simp

private noncomputable def stateEdgeStageImage [DecidableEq α] (r : α → ℝ) (past : Fin M → Finset α)
    (m : Fin M) : Finset ((Fin M × α × ℝ) × (Fin M × α × ℝ)) :=
  if hm : m.val + 1 < M then
    ((nestedRevenueStateLayer r past m) ×ˢ
      (nestedRevenueStateLayer r past ⟨m.val + 1, hm⟩)).image
      fun p ↦ ((m, p.1), (⟨m.val + 1, hm⟩, p.2))
  else ∅

private theorem card_stateEdgeStageImage_le [Fintype α] [DecidableEq α] (r : α → ℝ)
    (past : Fin M → Finset α) (m : Fin M) :
    (stateEdgeStageImage r past m).card ≤ (Fintype.card α) ^ 4 := by
  dsimp [stateEdgeStageImage]
  split_ifs with hm
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    refine (Nat.mul_le_mul (card_nestedRevenueStateLayer_le_fintype r past m)
      (card_nestedRevenueStateLayer_le_fintype r past ⟨m.val + 1, hm⟩)).trans_eq ?_
    ring
  · simp

private theorem nestedRevenueStateEdges_subset_biUnion [DecidableEq α] (r : α → ℝ)
    (past : Fin M → Finset α) :
    nestedRevenueStateEdges r past ⊆ Finset.univ.biUnion (stateEdgeStageImage r past) := by
  intro e he
  obtain ⟨hv1, hv2, hstep, _, _⟩ := mem_nestedRevenueStateEdges.mp he
  have hm : e.1.1.val + 1 < M := hstep ▸ e.2.1.isLt
  have hm_eq : e.2.1 = ⟨e.1.1.val + 1, hm⟩ := Fin.ext hstep
  refine Finset.mem_biUnion.mpr ⟨e.1.1, Finset.mem_univ _, ?_⟩
  dsimp [stateEdgeStageImage]
  rw [dite_eq_left hm, Finset.mem_image]
  refine ⟨(e.1.2, e.2.2), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · exact mem_nestedRevenueStateLayer.mpr (mem_nestedRevenueStateVertices.mp hv1)
  · rw [← hm_eq]
    exact mem_nestedRevenueStateLayer.mpr (mem_nestedRevenueStateVertices.mp hv2)
  · exact Prod.ext (Prod.ext rfl rfl) (Prod.ext hm_eq.symm rfl)

/-- The directed edge set `nestedRevenueStateEdges r past` has cardinality at most
`M * (Fintype.card α) ^ 4`. -/
theorem card_nestedRevenueStateEdges_le [Fintype α] [DecidableEq α] (r : α → ℝ)
    (past : Fin M → Finset α) :
    (nestedRevenueStateEdges r past).card ≤ M * (Fintype.card α) ^ 4 := by
  classical
  calc
    (nestedRevenueStateEdges r past).card
      ≤ (Finset.univ.biUnion (stateEdgeStageImage r past)).card :=
        Finset.card_le_card (nestedRevenueStateEdges_subset_biUnion r past)
    _ ≤ ∑ m : Fin M, (stateEdgeStageImage r past m).card := Finset.card_biUnion_le
    _ ≤ ∑ _m : Fin M, (Fintype.card α) ^ 4 :=
        Finset.sum_le_sum fun m _ ↦ card_stateEdgeStageImage_le r past m
    _ = M * (Fintype.card α) ^ 4 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end CardinalityBounds

/-! ### 3. Penalized Layered-Flow Dual Definitions -/

section PenalizedFlowDualDefs

variable {α : Type*} [DecidableEq α] {M : ℕ}

/-- Dual feasibility predicate for the penalized layered-flow LP under general error norm
`normKind` and tolerance `eta ≥ 0`. -/
@[expose]
def IsPenalizedFlowDualFeasible (r : α → ℝ) (past : Fin M → Finset α)
    (normKind : ErrNormKind) (pen : Fin M × α × ℝ → ℝ)
    (αv : Fin M → α → ℝ) (β γ : Fin M × α × ℝ → ℝ) (μ z : ℝ) (ζ : Fin M → α → ℝ) : Prop :=
  (∀ x ∈ nestedRevenueStateVertices r past,
    αv x.1 x.2.1 - (if x.1.val + 1 < M then β x else 0) -
      (if 0 < x.1.val then γ x else 0) + (if x.1.val = M - 1 then μ else 0) ≤
        (if x.1.val = M - 1 then x.2.2 else 0) + pen x) ∧
  (∀ e ∈ nestedRevenueStateEdges r past, β e.1 + γ e.2 ≤ 0) ∧
  match normKind with
  | .l1 => 0 ≤ z ∧ ∀ (m : Fin M), ∀ i ∈ past m, -z ≤ αv m i ∧ αv m i ≤ z
  | .lInf => ∀ (m : Fin M), ∀ i ∈ past m, 0 ≤ ζ m i ∧ -ζ m i ≤ αv m i ∧ αv m i ≤ ζ m i

/-- Definitional unfolding of `Optimization.IsPenalizedFlowDualFeasible`. -/
theorem isPenalizedFlowDualFeasible_def (r : α → ℝ) (past : Fin M → Finset α)
    (normKind : ErrNormKind) (pen : Fin M × α × ℝ → ℝ)
    (αv : Fin M → α → ℝ) (β γ : Fin M × α × ℝ → ℝ) (μ z : ℝ) (ζ : Fin M → α → ℝ) :
    IsPenalizedFlowDualFeasible r past normKind pen αv β γ μ z ζ =
      ((∀ x ∈ nestedRevenueStateVertices r past,
          αv x.1 x.2.1 - (if x.1.val + 1 < M then β x else 0) -
            (if 0 < x.1.val then γ x else 0) + (if x.1.val = M - 1 then μ else 0) ≤
              (if x.1.val = M - 1 then x.2.2 else 0) + pen x) ∧
        (∀ e ∈ nestedRevenueStateEdges r past, β e.1 + γ e.2 ≤ 0) ∧
        match normKind with
        | .l1 => 0 ≤ z ∧ ∀ (m : Fin M), ∀ i ∈ past m, -z ≤ αv m i ∧ αv m i ≤ z
        | .lInf =>
            ∀ (m : Fin M), ∀ i ∈ past m, 0 ≤ ζ m i ∧ -ζ m i ≤ αv m i ∧ αv m i ≤ ζ m i) :=
  rfl

/-- Logical equivalence unfolding `Optimization.IsPenalizedFlowDualFeasible`. -/
@[simp, grind =]
theorem isPenalizedFlowDualFeasible_iff {r : α → ℝ} {past : Fin M → Finset α}
    {normKind : ErrNormKind} {pen : Fin M × α × ℝ → ℝ}
    {αv : Fin M → α → ℝ} {β γ : Fin M × α × ℝ → ℝ} {μ z : ℝ} {ζ : Fin M → α → ℝ} :
    IsPenalizedFlowDualFeasible r past normKind pen αv β γ μ z ζ ↔
      (∀ x ∈ nestedRevenueStateVertices r past,
        αv x.1 x.2.1 - (if x.1.val + 1 < M then β x else 0) -
          (if 0 < x.1.val then γ x else 0) + (if x.1.val = M - 1 then μ else 0) ≤
            (if x.1.val = M - 1 then x.2.2 else 0) + pen x) ∧
      (∀ e ∈ nestedRevenueStateEdges r past, β e.1 + γ e.2 ≤ 0) ∧
      match normKind with
      | .l1 => 0 ≤ z ∧ ∀ (m : Fin M), ∀ i ∈ past m, -z ≤ αv m i ∧ αv m i ≤ z
      | .lInf =>
          ∀ (m : Fin M), ∀ i ∈ past m, 0 ≤ ζ m i ∧ -ζ m i ≤ αv m i ∧ αv m i ≤ ζ m i :=
  .rfl

omit [DecidableEq α] in
/-- Dual objective for the penalized layered-flow LP under general error norm `normKind`. -/
@[expose]
def penalizedFlowDualObj (past : Fin M → Finset α) (v : Fin M → α → ℝ)
    (normKind : ErrNormKind) (eta : ℝ) (αv : Fin M → α → ℝ) (μ z : ℝ)
    (ζ : Fin M → α → ℝ) : ℝ :=
  (∑ p ∈ activePastPairs past, v p.1 p.2 * αv p.1 p.2) + μ -
    match normKind with
    | .l1 => eta * z
    | .lInf => eta * ∑ p ∈ activePastPairs past, ζ p.1 p.2

omit [DecidableEq α] in
/-- Definitional unfolding of `Optimization.penalizedFlowDualObj`. -/
theorem penalizedFlowDualObj_def (past : Fin M → Finset α) (v : Fin M → α → ℝ)
    (normKind : ErrNormKind) (eta : ℝ) (αv : Fin M → α → ℝ) (μ z : ℝ)
    (ζ : Fin M → α → ℝ) :
    penalizedFlowDualObj past v normKind eta αv μ z ζ =
      (∑ p ∈ activePastPairs past, v p.1 p.2 * αv p.1 p.2) + μ -
        match normKind with
        | .l1 => eta * z
        | .lInf => eta * ∑ p ∈ activePastPairs past, ζ p.1 p.2 :=
  rfl

omit [DecidableEq α] in
/-- Evaluation of `Optimization.penalizedFlowDualObj` under the `ℓ₁` error norm. -/
@[simp]
theorem penalizedFlowDualObj_l1 (past : Fin M → Finset α) (v : Fin M → α → ℝ) (eta : ℝ)
    (αv : Fin M → α → ℝ) (μ z : ℝ) (ζ : Fin M → α → ℝ) :
    penalizedFlowDualObj past v .l1 eta αv μ z ζ =
      (∑ p ∈ activePastPairs past, v p.1 p.2 * αv p.1 p.2) + μ - eta * z :=
  rfl

omit [DecidableEq α] in
/-- Evaluation of `Optimization.penalizedFlowDualObj` under the `ℓ∞` error norm. -/
@[simp]
theorem penalizedFlowDualObj_lInf (past : Fin M → Finset α) (v : Fin M → α → ℝ) (eta : ℝ)
    (αv : Fin M → α → ℝ) (μ z : ℝ) (ζ : Fin M → α → ℝ) :
    penalizedFlowDualObj past v .lInf eta αv μ z ζ =
      (∑ p ∈ activePastPairs past, v p.1 p.2 * αv p.1 p.2) + μ -
        eta * ∑ p ∈ activePastPairs past, ζ p.1 p.2 :=
  rfl

/-- Dual feasibility predicate for the simplified zero-tolerance (`η = 0`) penalized layered-flow
LP using only `(αv, β, γ)`. -/
@[expose]
def IsPenalizedFlowDualZeroFeasible (r : α → ℝ) (past : Fin M → Finset α)
    (pen : Fin M × α × ℝ → ℝ) (αv : Fin M → α → ℝ) (β γ : Fin M × α × ℝ → ℝ) : Prop :=
  (∀ x ∈ nestedRevenueStateVertices r past,
    αv x.1 x.2.1 - (if x.1.val + 1 < M then β x else 0) -
      (if 0 < x.1.val then γ x else 0) ≤
        (if x.1.val = M - 1 then x.2.2 else 0) + pen x) ∧
  (∀ e ∈ nestedRevenueStateEdges r past, β e.1 + γ e.2 ≤ 0)

/-- Definitional unfolding of `Optimization.IsPenalizedFlowDualZeroFeasible`. -/
theorem isPenalizedFlowDualZeroFeasible_def (r : α → ℝ) (past : Fin M → Finset α)
    (pen : Fin M × α × ℝ → ℝ) (αv : Fin M → α → ℝ) (β γ : Fin M × α × ℝ → ℝ) :
    IsPenalizedFlowDualZeroFeasible r past pen αv β γ =
      ((∀ x ∈ nestedRevenueStateVertices r past,
          αv x.1 x.2.1 - (if x.1.val + 1 < M then β x else 0) -
            (if 0 < x.1.val then γ x else 0) ≤
              (if x.1.val = M - 1 then x.2.2 else 0) + pen x) ∧
        (∀ e ∈ nestedRevenueStateEdges r past, β e.1 + γ e.2 ≤ 0)) :=
  rfl

/-- Logical equivalence unfolding `Optimization.IsPenalizedFlowDualZeroFeasible`. -/
@[simp, grind =]
theorem isPenalizedFlowDualZeroFeasible_iff {r : α → ℝ} {past : Fin M → Finset α}
    {pen : Fin M × α × ℝ → ℝ} {αv : Fin M → α → ℝ} {β γ : Fin M × α × ℝ → ℝ} :
    IsPenalizedFlowDualZeroFeasible r past pen αv β γ ↔
      (∀ x ∈ nestedRevenueStateVertices r past,
        αv x.1 x.2.1 - (if x.1.val + 1 < M then β x else 0) -
          (if 0 < x.1.val then γ x else 0) ≤
            (if x.1.val = M - 1 then x.2.2 else 0) + pen x) ∧
      (∀ e ∈ nestedRevenueStateEdges r past, β e.1 + γ e.2 ≤ 0) :=
  .rfl

omit [DecidableEq α] in
/-- Dual objective for the simplified zero-tolerance (`η = 0`) penalized layered-flow LP. -/
@[expose]
def penalizedFlowDualZeroObj (past : Fin M → Finset α) (v : Fin M → α → ℝ)
    (αv : Fin M → α → ℝ) : ℝ :=
  ∑ p ∈ activePastPairs past, v p.1 p.2 * αv p.1 p.2

omit [DecidableEq α] in
/-- Definitional unfolding of `Optimization.penalizedFlowDualZeroObj`. -/
theorem penalizedFlowDualZeroObj_def (past : Fin M → Finset α) (v : Fin M → α → ℝ)
    (αv : Fin M → α → ℝ) :
    penalizedFlowDualZeroObj past v αv = ∑ p ∈ activePastPairs past, v p.1 p.2 * αv p.1 p.2 :=
  rfl

end PenalizedFlowDualDefs

/-! ### 4. Positive and Negative `Fin 2` Witnesses -/

section Witnesses

/-- Positive and negative `Fin 2` witness for `nestedBigMPenalty`: on a two-stage nested family
`{0} ⊂ {0, 1}` with revenues `r 0 = 1`, `r 1 = 2` and assortment `S = {0}`, the blocked vertex
`(1, 0, 2)` incurs penalty at least `5`, whereas the unblocked vertex `(1, 0, 1)` incurs penalty
`0`. -/
theorem nestedBigMPenalty_fin2_witness :
    let r : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    let past : Fin 2 → Finset (Fin 2) := fun m ↦ if m = 0 then {0} else {0, 1}
    let S : Finset (Fin 2) := {0}
    let vBad : Fin 2 × Fin 2 × ℝ := (1, 0, 2)
    let vGood : Fin 2 × Fin 2 × ℝ := (1, 0, 1)
    vBad ∈ nestedRevenueBlockedVertices r past S ∧
      5 ≤ nestedBigMPenalty r past 5 (assortmentIndicator S) vBad ∧
    vGood ∈ nestedRevenueStateVertices r past ∧
      vGood ∉ nestedRevenueBlockedVertices r past S ∧
      nestedBigMPenalty r past 5 (assortmentIndicator S) vGood = 0 := by
  intro r past S vBad vGood
  have hB1 : freshAssortmentBlock past 1 = {1} := by
    ext i
    rw [mem_freshAssortmentBlock]
    fin_cases i
    · constructor
      · intro h
        exact absurd (by simp [past] : (0 : Fin 2) ∈ past 0) (h.2 0 (by decide))
      · intro h
        simp at h
    · constructor
      · intro _
        simp
      · intro _
        refine ⟨by simp [past], fun m' hm' ↦ ?_⟩
        have hm0 : m' = 0 := Fin.ext (Nat.lt_one_iff.mp (Fin.mk_lt_mk.mp hm'))
        subst hm0
        simp [past]
  have hBadV : vBad ∈ nestedRevenueStateVertices r past := by
    rw [mem_nestedRevenueStateVertices]
    exact ⟨by simp [vBad, past], 1, by simp [vBad, past], by norm_num [vBad, r]⟩
  have hBad : vBad ∈ nestedRevenueBlockedVertices r past S := by
    rw [mem_nestedRevenueBlockedVertices]
    refine ⟨hBadV, Or.inr (Or.inl ⟨by simp [vBad, S], ?_, ?_⟩)⟩
    · rw [hB1]
      decide
    · rw [hB1]
      exact Finset.mem_image.mpr ⟨1, Finset.mem_singleton_self 1, by norm_num [vBad, r]⟩
  have hGoodV : vGood ∈ nestedRevenueStateVertices r past := by
    rw [mem_nestedRevenueStateVertices]
    exact ⟨by simp [vGood, past], 0, by simp [vGood, past], by norm_num [vGood, r]⟩
  have hGoodNB : vGood ∉ nestedRevenueBlockedVertices r past S := by
    rw [mem_nestedRevenueBlockedVertices]
    rintro ⟨_, ⟨_, h1, _⟩ | ⟨_, _, h2⟩ | h3⟩
    · simp [vGood, hB1] at h1
    · obtain ⟨j, hj, hrj⟩ := Finset.mem_image.mp h2
      rw [hB1, Finset.mem_singleton] at hj
      subst hj
      norm_num [vGood, r] at hrj
    · obtain ⟨j, hj, hrj⟩ := Finset.mem_image.mp h3
      rw [Finset.mem_sdiff, hB1, Finset.mem_singleton] at hj
      rcases hj with ⟨rfl, _⟩
      norm_num [vGood, r] at hrj
  exact ⟨hBad, nestedBigMPenalty_ge_of_mem_blocked (by norm_num) hBad, hGoodV, hGoodNB,
    nestedBigMPenalty_eq_zero_of_notMem_blocked hGoodV hGoodNB⟩

/-- Positive and negative `Fin 2` witness for `IsPenalizedFlowDualZeroFeasible` and
`penalizedFlowDualZeroObj`: an explicit dual-feasible tuple attains objective value `1`, while an
infeasible multiplier violates the vertex dual inequality. -/
theorem isPenalizedFlowDualZeroFeasible_fin2_witness :
    let r : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    let past : Fin 2 → Finset (Fin 2) := fun m ↦ if m = 0 then {0} else {0, 1}
    let v : Fin 2 → Fin 2 → ℝ := fun m _ ↦ if m = 0 then 1 else 1 / 2
    let pen : Fin 2 × Fin 2 × ℝ → ℝ := fun _ ↦ 0
    let αvGood : Fin 2 → Fin 2 → ℝ := fun m _ ↦ if m = 0 then 0 else 1
    let αvBad : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
    (IsPenalizedFlowDualZeroFeasible r past pen αvGood 0 0 ∧
      penalizedFlowDualZeroObj past v αvGood = 1) ∧
    ¬ IsPenalizedFlowDualZeroFeasible r past pen αvBad 0 0 := by
  intro r past v pen αvGood αvBad
  have hL0 : nestedRevenueStateLayer r past 0 = {(0, (1 : ℝ))} := by
    ext ⟨i, κ⟩
    rw [mem_nestedRevenueStateLayer]
    fin_cases i <;> simp [past, r, eq_comm]
  have hL1 : nestedRevenueStateLayer r past 1 =
      {(0, (1 : ℝ)), (0, (2 : ℝ)), (1, (1 : ℝ)), (1, (2 : ℝ))} := by
    ext ⟨i, κ⟩
    rw [mem_nestedRevenueStateLayer]
    fin_cases i <;> simp [past, r, eq_comm]
  have hDGood : IsPenalizedFlowDualZeroFeasible r past pen αvGood 0 0 := by
    rw [isPenalizedFlowDualZeroFeasible_iff]
    refine ⟨fun x hx ↦ ?_, fun _ _ ↦ by norm_num⟩
    have hxL : x.2 ∈ nestedRevenueStateLayer r past x.1 :=
      mem_nestedRevenueStateLayer.mpr (mem_nestedRevenueStateVertices.mp hx)
    rcases x with ⟨m, i, κ⟩
    fin_cases m
    · norm_num [αvGood, pen]
    · have hxL1 : (i, κ) ∈ nestedRevenueStateLayer r past 1 := by simpa using hxL
      rw [hL1] at hxL1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxL1
      rcases hxL1 with h | h | h | h <;>
        (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; norm_num [αvGood, pen])
  have hObj : penalizedFlowDualZeroObj past v αvGood = 1 := by
    rw [penalizedFlowDualZeroObj_def, activePastPairs_def, Finset.sum_map]
    simp only [Equiv.coe_toEmbedding, Equiv.sigmaEquivProd_apply]
    rw [← Finset.sum_sigma' (f := fun m i ↦ v m i * αvGood m i), Fin.sum_univ_two]
    have h0 : ∑ i ∈ past 0, v 0 i * αvGood 0 i = 0 := by
      have : past 0 = {0} := rfl
      rw [this, Finset.sum_singleton]
      norm_num [v, αvGood]
    have h1 : ∑ i ∈ past 1, v 1 i * αvGood 1 i = 1 := by
      have : past 1 = {0, 1} := rfl
      rw [this, Finset.sum_pair (by decide)]
      norm_num [v, αvGood]
    linarith
  have hDBad : ¬ IsPenalizedFlowDualZeroFeasible r past pen αvBad 0 0 := by
    rw [isPenalizedFlowDualZeroFeasible_iff]
    intro h
    have hv0 : ((0 : Fin 2), (0 : Fin 2), (1 : ℝ)) ∈ nestedRevenueStateVertices r past :=
      mem_nestedRevenueStateVertices.mpr (mem_nestedRevenueStateLayer.mp (by rw [hL0]; simp))
    have hle := h.1 _ hv0
    norm_num [αvBad, pen] at hle
  exact ⟨⟨hDGood, hObj⟩, hDBad⟩

/-- Positive and negative `Fin 2` witness for `IsPenalizedFlowDualFeasible` and
`penalizedFlowDualObj` under both `ℓ₁` and `ℓ∞` residual error norms. -/
theorem isPenalizedFlowDualFeasible_fin2_witness :
    let r : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    let past : Fin 2 → Finset (Fin 2) := fun m ↦ if m = 0 then {0} else {0, 1}
    let v : Fin 2 → Fin 2 → ℝ := fun m _ ↦ if m = 0 then 1 else 1 / 2
    let pen : Fin 2 × Fin 2 × ℝ → ℝ := fun _ ↦ 0
    let αv : Fin 2 → Fin 2 → ℝ := fun m _ ↦ if m = 0 then 0 else 1
    let ζ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    (IsPenalizedFlowDualFeasible r past .l1 pen αv 0 0 0 1 0 ∧
      penalizedFlowDualObj past v .l1 (1 / 2) αv 0 1 0 = 1 / 2) ∧
    (IsPenalizedFlowDualFeasible r past .lInf pen αv 0 0 0 0 ζ ∧
      penalizedFlowDualObj past v .lInf (1 / 4) αv 0 0 ζ = 1 / 4) ∧
    ¬ IsPenalizedFlowDualFeasible r past .l1 pen αv 0 0 0 (-1) 0 := by
  intro r past v pen αv ζ
  have hL1 : nestedRevenueStateLayer r past 1 =
      {(0, (1 : ℝ)), (0, (2 : ℝ)), (1, (1 : ℝ)), (1, (2 : ℝ))} := by
    ext ⟨i, κ⟩
    rw [mem_nestedRevenueStateLayer]
    fin_cases i <;> simp [past, r, eq_comm]
  have hV : ∀ x ∈ nestedRevenueStateVertices r past,
      αv x.1 x.2.1 - (if x.1.val + 1 < 2 then (0 : ℝ) else 0) -
        (if 0 < x.1.val then (0 : ℝ) else 0) + (if x.1.val = 2 - 1 then (0 : ℝ) else 0) ≤
          (if x.1.val = 2 - 1 then x.2.2 else 0) + pen x := by
    intro x hx
    have hxL : x.2 ∈ nestedRevenueStateLayer r past x.1 :=
      mem_nestedRevenueStateLayer.mpr (mem_nestedRevenueStateVertices.mp hx)
    rcases x with ⟨m, i, κ⟩
    fin_cases m
    · norm_num [αv, pen]
    · have hxL1 : (i, κ) ∈ nestedRevenueStateLayer r past 1 := by simpa using hxL
      rw [hL1] at hxL1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxL1
      rcases hxL1 with h | h | h | h <;>
        (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; norm_num [αv, pen])
  have hDl1 : IsPenalizedFlowDualFeasible r past .l1 pen αv 0 0 0 1 0 := by
    rw [isPenalizedFlowDualFeasible_iff]
    refine ⟨hV, fun _ _ ↦ by norm_num, by norm_num, fun m _ _ ↦ ?_⟩
    fin_cases m <;> norm_num [αv]
  have hDlInf : IsPenalizedFlowDualFeasible r past .lInf pen αv 0 0 0 0 ζ := by
    rw [isPenalizedFlowDualFeasible_iff]
    refine ⟨hV, fun _ _ ↦ by norm_num, fun m _ _ ↦ ?_⟩
    fin_cases m <;> norm_num [αv, ζ]
  have hSumV : ∑ p ∈ activePastPairs past, v p.1 p.2 * αv p.1 p.2 = 1 := by
    rw [activePastPairs_def, Finset.sum_map]
    simp only [Equiv.coe_toEmbedding, Equiv.sigmaEquivProd_apply]
    rw [← Finset.sum_sigma' (f := fun m i ↦ v m i * αv m i), Fin.sum_univ_two]
    have h0 : ∑ i ∈ past 0, v 0 i * αv 0 i = 0 := by
      have : past 0 = {0} := rfl
      rw [this, Finset.sum_singleton]
      norm_num [v, αv]
    have h1 : ∑ i ∈ past 1, v 1 i * αv 1 i = 1 := by
      have : past 1 = {0, 1} := rfl
      rw [this, Finset.sum_pair (by decide)]
      norm_num [v, αv]
    linarith
  have hObjl1 : penalizedFlowDualObj past v .l1 (1 / 2) αv 0 1 0 = 1 / 2 := by
    rw [penalizedFlowDualObj_l1, hSumV]
    norm_num
  have hObjlInf : penalizedFlowDualObj past v .lInf (1 / 4) αv 0 0 ζ = 1 / 4 := by
    rw [penalizedFlowDualObj_lInf, hSumV]
    have hSumZ : ∑ p ∈ activePastPairs past, ζ p.1 p.2 = 3 := by
      rw [activePastPairs_def, Finset.sum_map]
      simp only [Equiv.coe_toEmbedding, Equiv.sigmaEquivProd_apply]
      rw [← Finset.sum_sigma', Fin.sum_univ_two]
      have h0 : ∑ i ∈ past 0, ζ 0 i = 1 := by
        have : past 0 = {0} := rfl
        rw [this, Finset.sum_singleton]
      have h1 : ∑ i ∈ past 1, ζ 1 i = 2 := by
        have : past 1 = {0, 1} := rfl
        rw [this, Finset.sum_pair (by decide)]
        norm_num [ζ]
      linarith
    rw [hSumZ]
    norm_num
  have hBad : ¬ IsPenalizedFlowDualFeasible r past .l1 pen αv 0 0 0 (-1) 0 := by
    rw [isPenalizedFlowDualFeasible_iff]
    rintro ⟨_, _, hz, _⟩
    linarith
  exact ⟨⟨hDl1, hObjl1⟩, ⟨hDlInf, hObjlInf⟩, hBad⟩

end Witnesses

end Optimization
