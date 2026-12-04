/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Robust.NestedAssortmentLP
public import PaperLib.Optimization.Robust.NestedAssortmentPenalty

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Standard-Form LP Encoding and Strong Duality Attainment for Penalized Nested Assortment Flows

This module encodes the penalized layered-flow linear program on the nested revenue-state DAG
`(nestedRevenueStateVertices r past, nestedRevenueStateEdges r past)` into standard LP form
`min {c ⬝ᵥ y | A *ᵥ y = b, y ≥ 0}` over both `ℓ₁` and `ℓ∞` residual error norms, proving
unconditional simultaneous primal-dual attainment
(`Optimization.exists_penalizedFlowDual_eq_primal_l1` and
`Optimization.exists_penalizedFlowDual_eq_primal_lInf`) from
`Optimization.nestedPenalizedLPObj_bddBelow`.

## Main declarations

* `Optimization.nestedPenalizedLPObj_bddBelow`: uniform lower bound on `nestedPenalizedLPObj`
  over all `IsNestedRelaxedFlowFeasible` flows.
* `Optimization.exists_penalizedFlowDual_eq_primal_l1`: simultaneous primal and dual optimal
  attainment with zero duality gap for the `ℓ₁` residual error norm.
* `Optimization.exists_penalizedFlowDual_eq_primal_lInf`: simultaneous primal and dual optimal
  attainment with zero duality gap for the `ℓ∞` residual error norm and tolerance `0 ≤ eta`.
* `Optimization.nestedFlowForm_fin2_witness`: unconditional `Fin 2` witness jointly instantiating
  both `.l1` and `.lInf` strong duality attainment at `eta = 1 / 4`.

## Verification

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators Matrix

namespace Optimization

open ProbabilityTheory LinearProgramming

section StandardFormEncoding

universe u

variable {α : Type u} [DecidableEq α] {M : ℕ}

private abbrev VIdx (r : α → ℝ) (past : Fin M → Finset α) :=
  {x : Fin M × α × ℝ // x ∈ nestedRevenueStateVertices r past}

private abbrev EIdx (r : α → ℝ) (past : Fin M → Finset α) :=
  {e : (Fin M × α × ℝ) × (Fin M × α × ℝ) // e ∈ nestedRevenueStateEdges r past}

private abbrev PIdx (past : Fin M → Finset α) :=
  {p : Fin M × α // p ∈ activePastPairs past}

private abbrev OutIdx (r : α → ℝ) (past : Fin M → Finset α) :=
  {x : Fin M × α × ℝ //
    x ∈ (nestedRevenueStateVertices r past).filter fun y ↦ y.1.val + 1 < M}

private abbrev InIdx (r : α → ℝ) (past : Fin M → Finset α) :=
  {x : Fin M × α × ℝ //
    x ∈ (nestedRevenueStateVertices r past).filter fun y ↦ 0 < y.1.val}

private abbrev FlowPrimalIdx (r : α → ℝ) (past : Fin M → Finset α) (SIdx : Type u) :=
  (VIdx r past ⊕ EIdx r past) ⊕ ((PIdx past ⊕ PIdx past) ⊕ SIdx)

private abbrev FlowRowIdx (r : α → ℝ) (past : Fin M → Finset α) (SIdx : Type u) :=
  (PIdx past ⊕ (OutIdx r past ⊕ InIdx r past)) ⊕ (PUnit.{u + 1} ⊕ SIdx)

private noncomputable def flowLPMatrix (r : α → ℝ) (past : Fin M → Finset α)
    {SIdx : Type u} (normMatch : SIdx → PIdx past → Prop) :
    Matrix (FlowRowIdx r past SIdx) (FlowPrimalIdx r past SIdx) ℝ := by
  classical
  exact Matrix.of fun row col ↦
    match row, col with
    | .inl (.inl p), .inl (.inl x) =>
        if x.1.1 = p.1.1 ∧ x.1.2.1 = p.1.2 then 1 else 0
    | .inl (.inl p), .inr (.inl (.inl p')) => if p' = p then -1 else 0
    | .inl (.inl p), .inr (.inl (.inr p')) => if p' = p then 1 else 0
    | .inl (.inr (.inl xOut)), .inl (.inl x) => if x.1 = xOut.1 then -1 else 0
    | .inl (.inr (.inl xOut)), .inl (.inr e) => if e.1.1 = xOut.1 then 1 else 0
    | .inl (.inr (.inr xIn)), .inl (.inl x) => if x.1 = xIn.1 then -1 else 0
    | .inl (.inr (.inr xIn)), .inl (.inr e) => if e.1.2 = xIn.1 then 1 else 0
    | .inr (.inl .unit), .inl (.inl x) => if x.1.1.val = M - 1 then 1 else 0
    | .inr (.inr s), .inr (.inl (.inl p)) => if normMatch s p then 1 else 0
    | .inr (.inr s), .inr (.inl (.inr p)) => if normMatch s p then 1 else 0
    | .inr (.inr s), .inr (.inr s') => if s' = s then 1 else 0
    | _, _ => 0

private def flowLPRHS (r : α → ℝ) (past : Fin M → Finset α) (v : Fin M → α → ℝ) (eta : ℝ)
    (SIdx : Type u) : FlowRowIdx r past SIdx → ℝ
  | .inl (.inl p) => v p.1.1 p.1.2
  | .inl (.inr _) => 0
  | .inr (.inl .unit) => 1
  | .inr (.inr _) => eta

private def flowLPCost (r : α → ℝ) (past : Fin M → Finset α)
    (pen : Fin M × α × ℝ → ℝ) (SIdx : Type u) : FlowPrimalIdx r past SIdx → ℝ
  | .inl (.inl x) => (if x.1.1.val = M - 1 then x.1.2.2 else 0) + pen x.1
  | _ => 0

private theorem sum_VIdx_eq_sum_layer_last [NeZero M] (r : α → ℝ) (past : Fin M → Finset α)
    (φ : Fin M × α × ℝ → ℝ) :
    (∑ x : VIdx r past, if x.1.1.val = M - 1 then φ x.1 else 0) =
      ∑ u ∈ nestedRevenueStateLayer r past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩,
        φ (⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩, u) := by
  classical
  let mLast : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩
  rw [Finset.sum_coe_sort (nestedRevenueStateVertices r past)
    (fun x ↦ if x.1.val = M - 1 then φ x else 0)]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ ↦ x.2) ?_ ?_ ?_ ?_
  · intro x hx
    have hV := (Finset.mem_filter.mp hx).1
    have hm : x.1 = mLast := Fin.ext (Finset.mem_filter.mp hx).2
    have hV' : (mLast, x.2) ∈ nestedRevenueStateVertices r past := by
      have : x = (mLast, x.2) := Prod.ext hm rfl
      exact this ▸ hV
    exact mem_nestedRevenueStateLayer.mpr (mem_nestedRevenueStateVertices.mp hV')
  · intro x₁ hx₁ x₂ hx₂ hEq
    have hm₁ : x₁.1 = mLast := Fin.ext (Finset.mem_filter.mp hx₁).2
    have hm₂ : x₂.1 = mLast := Fin.ext (Finset.mem_filter.mp hx₂).2
    exact Prod.ext (hm₁.trans hm₂.symm) hEq
  · intro u hu
    refine ⟨(mLast, u), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
    exact mem_nestedRevenueStateVertices.mpr (mem_nestedRevenueStateLayer.mp hu)
  · intro x hx
    have hm : x.1 = mLast := Fin.ext (Finset.mem_filter.mp hx).2
    have hx_eq : x = (mLast, x.2) := Prod.ext hm rfl
    exact congrArg φ hx_eq

private theorem sum_VIdx_eq_sum_image_r (r : α → ℝ) (past : Fin M → Finset α)
    (p : PIdx past) (φ : Fin M × α × ℝ → ℝ) :
    (∑ x : VIdx r past, if x.1.1 = p.1.1 ∧ x.1.2.1 = p.1.2 then φ x.1 else 0) =
      ∑ κ ∈ (past p.1.1).image r, φ (p.1.1, p.1.2, κ) := by
  classical
  rw [Finset.sum_coe_sort (nestedRevenueStateVertices r past)
    (fun x ↦ if x.1 = p.1.1 ∧ x.2.1 = p.1.2 then φ x else 0)]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ ↦ x.2.2) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hV, hm, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, j, hj, hrj⟩ := mem_nestedRevenueStateVertices.mp hV
    rw [hm] at hj
    exact Finset.mem_image.mpr ⟨j, hj, hrj⟩
  · intro x₁ hx₁ x₂ hx₂ hEq
    obtain ⟨_, hm₁, hi₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨_, hm₂, hi₂⟩ := Finset.mem_filter.mp hx₂
    exact Prod.ext (hm₁.trans hm₂.symm) (Prod.ext (hi₁.trans hi₂.symm) hEq)
  · intro κ hκ
    obtain ⟨j, hj, hrj⟩ := Finset.mem_image.mp hκ
    refine ⟨(p.1.1, p.1.2, κ), Finset.mem_filter.mpr ⟨?_, rfl, rfl⟩, rfl⟩
    exact mem_nestedRevenueStateVertices.mpr ⟨mem_activePastPairs.mp p.2, j, hj, hrj⟩
  · intro x hx
    obtain ⟨_, hm, hi⟩ := Finset.mem_filter.mp hx
    have : x = (p.1.1, p.1.2, x.2.2) := Prod.ext hm (Prod.ext hi rfl)
    rw [← this]

private theorem sum_EIdx_out_eq_sum_layer (r : α → ℝ) (past : Fin M → Finset α)
    (xOut : OutIdx r past) (f : Fin M → α × ℝ → α × ℝ → ℝ)
    (hf_supp : ∀ (m : Fin M) (hm : m.val + 1 < M) u w,
      ((m, u), (⟨m.val + 1, hm⟩, w)) ∉ nestedRevenueStateEdges r past → f m u w = 0) :
    (∑ e : EIdx r past, if e.1.1 = xOut.1 then f e.1.1.1 e.1.1.2 e.1.2.2 else 0) =
      ∑ w ∈ nestedRevenueStateLayer r past
          ⟨xOut.1.1.val + 1, (Finset.mem_filter.mp xOut.2).2⟩,
        f xOut.1.1 xOut.1.2 w := by
  classical
  have hm : xOut.1.1.val + 1 < M := (Finset.mem_filter.mp xOut.2).2
  let m' : Fin M := ⟨xOut.1.1.val + 1, hm⟩
  rw [Finset.sum_coe_sort (nestedRevenueStateEdges r past)
    (fun e ↦ if e.1 = xOut.1 then f e.1.1 e.1.2 e.2.2 else 0)]
  rw [← Finset.sum_filter]
  have hsub : ((nestedRevenueStateEdges r past).filter fun e ↦ e.1 = xOut.1).image
      (fun e ↦ e.2.2) ⊆ nestedRevenueStateLayer r past m' := by
    intro w hw
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨heE, he1⟩ := Finset.mem_filter.mp he
    obtain ⟨_, hv2, hstep, _, _⟩ := mem_nestedRevenueStateEdges.mp heE
    have hm2 : e.2.1 = m' := Fin.ext (by rw [hstep, he1])
    have hv2' : (m', e.2.2) ∈ nestedRevenueStateVertices r past := by
      have : e.2 = (m', e.2.2) := Prod.ext hm2 rfl
      exact this ▸ hv2
    exact mem_nestedRevenueStateLayer.mpr (mem_nestedRevenueStateVertices.mp hv2')
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [(Finset.mem_filter.mp he).2]
    · intro e₁ he₁ e₂ he₂ hEq
      obtain ⟨he₁E, h1⟩ := Finset.mem_filter.mp he₁
      obtain ⟨he₂E, h2⟩ := Finset.mem_filter.mp he₂
      have hm1 : e₁.2.1 = m' := Fin.ext (by rw [(mem_nestedRevenueStateEdges.mp he₁E).2.2.1, h1])
      have hm2 : e₂.2.1 = m' := Fin.ext (by rw [(mem_nestedRevenueStateEdges.mp he₂E).2.2.1, h2])
      exact Prod.ext (h1.trans h2.symm) (Prod.ext (hm1.trans hm2.symm) hEq)
  · intro w _ hnot
    refine hf_supp xOut.1.1 hm xOut.1.2 w fun heE ↦ hnot ?_
    exact Finset.mem_image.mpr ⟨(xOut.1, (m', w)), Finset.mem_filter.mpr ⟨heE, rfl⟩, rfl⟩

private theorem sum_EIdx_in_eq_sum_layer (r : α → ℝ) (past : Fin M → Finset α)
    (xIn : InIdx r past) (f : Fin M → α × ℝ → α × ℝ → ℝ)
    (hf_supp : ∀ (m : Fin M) (hm : m.val + 1 < M) u w,
      ((m, u), (⟨m.val + 1, hm⟩, w)) ∉ nestedRevenueStateEdges r past → f m u w = 0) :
    (∑ e : EIdx r past, if e.1.2 = xIn.1 then f e.1.1.1 e.1.1.2 e.1.2.2 else 0) =
      ∑ u ∈ nestedRevenueStateLayer r past
          ⟨xIn.1.1.val - 1, by have := (Finset.mem_filter.mp xIn.2).2; omega⟩,
        f ⟨xIn.1.1.val - 1, by have := (Finset.mem_filter.mp xIn.2).2; omega⟩ u xIn.1.2 := by
  classical
  have hm : 0 < xIn.1.1.val := (Finset.mem_filter.mp xIn.2).2
  let m₀ : Fin M := ⟨xIn.1.1.val - 1, by omega⟩
  have hm₀ : m₀.val + 1 < M := by dsimp [m₀]; omega
  have hm_succ : (⟨m₀.val + 1, hm₀⟩ : Fin M) = xIn.1.1 := by ext; dsimp [m₀]; omega
  rw [Finset.sum_coe_sort (nestedRevenueStateEdges r past)
    (fun e ↦ if e.2 = xIn.1 then f e.1.1 e.1.2 e.2.2 else 0)]
  rw [← Finset.sum_filter]
  have hsub : ((nestedRevenueStateEdges r past).filter fun e ↦ e.2 = xIn.1).image
      (fun e ↦ e.1.2) ⊆ nestedRevenueStateLayer r past m₀ := by
    intro u hu
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨heE, he2⟩ := Finset.mem_filter.mp he
    obtain ⟨hv1, _, hstep, _, _⟩ := mem_nestedRevenueStateEdges.mp heE
    have hm1 : e.1.1 = m₀ := Fin.ext (by
      have h1 : e.2.1.val = xIn.1.1.val := congrArg (fun t ↦ t.1.val) he2
      dsimp [m₀]; omega)
    have hv1' : (m₀, e.1.2) ∈ nestedRevenueStateVertices r past := by
      have : e.1 = (m₀, e.1.2) := Prod.ext hm1 rfl
      exact this ▸ hv1
    exact mem_nestedRevenueStateLayer.mpr (mem_nestedRevenueStateVertices.mp hv1')
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      obtain ⟨heE, he2⟩ := Finset.mem_filter.mp he
      have hstep := (mem_nestedRevenueStateEdges.mp heE).2.2.1
      have hm1 : e.1.1 = m₀ := Fin.ext (by
        have h1 : e.2.1.val = xIn.1.1.val := congrArg (fun t ↦ t.1.val) he2
        dsimp [m₀]; omega)
      rw [hm1, he2]
    · intro e₁ he₁ e₂ he₂ hEq
      obtain ⟨he₁E, h1⟩ := Finset.mem_filter.mp he₁
      obtain ⟨he₂E, h2⟩ := Finset.mem_filter.mp he₂
      have hm1 : e₁.1.1 = m₀ := Fin.ext (by
        have h' : e₁.2.1.val = xIn.1.1.val := congrArg (fun t ↦ t.1.val) h1
        have hs := (mem_nestedRevenueStateEdges.mp he₁E).2.2.1
        dsimp [m₀]; omega)
      have hm2 : e₂.1.1 = m₀ := Fin.ext (by
        have h' : e₂.2.1.val = xIn.1.1.val := congrArg (fun t ↦ t.1.val) h2
        have hs := (mem_nestedRevenueStateEdges.mp he₂E).2.2.1
        dsimp [m₀]; omega)
      exact Prod.ext (Prod.ext (hm1.trans hm2.symm) hEq) (h1.trans h2.symm)
  · intro u _ hnot
    refine hf_supp m₀ hm₀ u xIn.1.2 fun heE ↦ hnot ?_
    have heE' : ((m₀, u), xIn.1) ∈ nestedRevenueStateEdges r past := by
      simpa [hm_succ] using heE
    exact Finset.mem_image.mpr ⟨((m₀, u), xIn.1), Finset.mem_filter.mpr ⟨heE', rfl⟩, rfl⟩

private theorem flowLPCost_dotProduct_eq [NeZero M] (r : α → ℝ) (past : Fin M → Finset α)
    (pen : Fin M × α × ℝ → ℝ) {SIdx : Type u} [Fintype SIdx]
    (y : FlowPrimalIdx r past SIdx → ℝ) :
    flowLPCost r past pen SIdx ⬝ᵥ y =
      nestedPenalizedLPObj r past pen (fun m u ↦
        if h : (m, u) ∈ nestedRevenueStateVertices r past then y (.inl (.inl ⟨(m, u), h⟩)) else 0)
      := by
  classical
  let g : Fin M → α × ℝ → ℝ := fun m u ↦
    if h : (m, u) ∈ nestedRevenueStateVertices r past then y (.inl (.inl ⟨(m, u), h⟩)) else 0
  have h1 : flowLPCost r past pen SIdx ⬝ᵥ y =
      ∑ x : VIdx r past,
        ((if x.1.1.val = M - 1 then x.1.2.2 else 0) + pen x.1) * y (.inl (.inl x)) := by
    simp [dotProduct, flowLPCost, Fintype.sum_sum_type]
  rw [h1, nestedPenalizedLPObj_def, nestedCompactLPObj_def]
  have hsplit : (∑ x : VIdx r past,
        ((if x.1.1.val = M - 1 then x.1.2.2 else 0) + pen x.1) * y (.inl (.inl x))) =
      (∑ x : VIdx r past, if x.1.1.val = M - 1 then x.1.2.2 * g x.1.1 x.1.2 else 0) +
      ∑ x : VIdx r past, pen x.1 * g x.1.1 x.1.2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hgx : g x.1.1 x.1.2 = y (.inl (.inl x)) := dite_eq_left x.2
    rw [hgx, add_mul]
    split_ifs <;> ring
  rw [hsplit, sum_VIdx_eq_sum_layer_last r past (fun x ↦ x.2.2 * g x.1 x.2),
    Finset.sum_coe_sort (nestedRevenueStateVertices r past) (fun x ↦ pen x * g x.1 x.2)]

private theorem flowLP_dual_vertex_eval (r : α → ℝ) (past : Fin M → Finset α)
    {SIdx : Type u} [Fintype SIdx] (normMatch : SIdx → PIdx past → Prop)
    (w : FlowRowIdx r past SIdx → ℝ) (x : VIdx r past) :
    ((flowLPMatrix r past normMatch)ᵀ *ᵥ w) (.inl (.inl x)) =
      w (.inl (.inl ⟨(x.1.1, x.1.2.1), mem_activePastPairs.mpr
        (mem_nestedRevenueStateVertices.mp x.2).1⟩)) -
      (if h : x.1.1.val + 1 < M then
        w (.inl (.inr (.inl ⟨x.1, Finset.mem_filter.mpr ⟨x.2, h⟩⟩))) else 0) -
      (if h : 0 < x.1.1.val then
        w (.inl (.inr (.inr ⟨x.1, Finset.mem_filter.mpr ⟨x.2, h⟩⟩))) else 0) +
      (if x.1.1.val = M - 1 then w (.inr (.inl .unit)) else 0) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, flowLPMatrix, Matrix.of_apply,
    Fintype.sum_sum_type, Fintype.sum_unique, zero_mul, Finset.sum_const_zero, add_zero]
  have hp : (∑ p : PIdx past,
      (if x.1.1 = p.1.1 ∧ x.1.2.1 = p.1.2 then (1 : ℝ) else 0) * w (.inl (.inl p))) =
      w (.inl (.inl ⟨(x.1.1, x.1.2.1), mem_activePastPairs.mpr
        (mem_nestedRevenueStateVertices.mp x.2).1⟩)) := by
    rw [Finset.sum_eq_single ⟨(x.1.1, x.1.2.1), mem_activePastPairs.mpr
      (mem_nestedRevenueStateVertices.mp x.2).1⟩]
    · simp
    · intro p _ hne
      have hnot : ¬ (x.1.1 = p.1.1 ∧ x.1.2.1 = p.1.2) := by
        rintro ⟨h1, h2⟩
        exact hne (Subtype.ext (Prod.ext h1.symm h2.symm))
      simp [hnot]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hout : (∑ xOut : OutIdx r past,
      (if x.1 = xOut.1 then (-1 : ℝ) else 0) * w (.inl (.inr (.inl xOut)))) =
      -(if h : x.1.1.val + 1 < M then
        w (.inl (.inr (.inl ⟨x.1, Finset.mem_filter.mpr ⟨x.2, h⟩⟩))) else 0) := by
    by_cases h : x.1.1.val + 1 < M
    · rw [dite_eq_left h, Finset.sum_eq_single ⟨x.1, Finset.mem_filter.mpr ⟨x.2, h⟩⟩]
      · simp
      · intro xOut _ hne
        have hnot : x.1 ≠ xOut.1 := fun hEq ↦ hne (Subtype.ext hEq.symm)
        simp [hnot]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [dite_eq_right h, neg_zero]
      refine Finset.sum_eq_zero fun xOut _ ↦ ?_
      have hnot : x.1 ≠ xOut.1 := fun hEq ↦ h (hEq ▸ (Finset.mem_filter.mp xOut.2).2)
      simp [hnot]
  have hin : (∑ xIn : InIdx r past,
      (if x.1 = xIn.1 then (-1 : ℝ) else 0) * w (.inl (.inr (.inr xIn)))) =
      -(if h : 0 < x.1.1.val then
        w (.inl (.inr (.inr ⟨x.1, Finset.mem_filter.mpr ⟨x.2, h⟩⟩))) else 0) := by
    by_cases h : 0 < x.1.1.val
    · rw [dite_eq_left h, Finset.sum_eq_single ⟨x.1, Finset.mem_filter.mpr ⟨x.2, h⟩⟩]
      · simp
      · intro xIn _ hne
        have hnot : x.1 ≠ xIn.1 := fun hEq ↦ hne (Subtype.ext hEq.symm)
        simp [hnot]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [dite_eq_right h, neg_zero]
      refine Finset.sum_eq_zero fun xIn _ ↦ ?_
      have hnot : x.1 ≠ xIn.1 := fun hEq ↦ h (hEq ▸ (Finset.mem_filter.mp xIn.2).2)
      simp [hnot]
  have hlast : (if x.1.1.val = M - 1 then (1 : ℝ) else 0) * w (.inr (.inl .unit)) =
      if x.1.1.val = M - 1 then w (.inr (.inl .unit)) else 0 := by
    split_ifs <;> simp
  rw [hp, hout, hin, hlast]
  ring

private theorem flowLP_dual_edge_eval (r : α → ℝ) (past : Fin M → Finset α)
    {SIdx : Type u} [Fintype SIdx] (normMatch : SIdx → PIdx past → Prop)
    (w : FlowRowIdx r past SIdx → ℝ) (e : EIdx r past) :
    ((flowLPMatrix r past normMatch)ᵀ *ᵥ w) (.inl (.inr e)) =
      w (.inl (.inr (.inl ⟨e.1.1, Finset.mem_filter.mpr
        ⟨(mem_nestedRevenueStateEdges.mp e.2).1,
          (mem_nestedRevenueStateEdges.mp e.2).2.2.1 ▸ e.1.2.1.isLt⟩⟩))) +
      w (.inl (.inr (.inr ⟨e.1.2, Finset.mem_filter.mpr
        ⟨(mem_nestedRevenueStateEdges.mp e.2).2.1, by
          have := (mem_nestedRevenueStateEdges.mp e.2).2.2.1; omega⟩⟩))) := by
  classical
  have he := mem_nestedRevenueStateEdges.mp e.2
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, flowLPMatrix, Matrix.of_apply,
    Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  have hout : (∑ xOut : OutIdx r past,
      (if e.1.1 = xOut.1 then (1 : ℝ) else 0) * w (.inl (.inr (.inl xOut)))) =
      w (.inl (.inr (.inl ⟨e.1.1, Finset.mem_filter.mpr ⟨he.1, he.2.2.1 ▸ e.1.2.1.isLt⟩⟩))) := by
    rw [Finset.sum_eq_single ⟨e.1.1, Finset.mem_filter.mpr ⟨he.1, he.2.2.1 ▸ e.1.2.1.isLt⟩⟩]
    · simp
    · intro xOut _ hne
      have hnot : e.1.1 ≠ xOut.1 := fun hEq ↦ hne (Subtype.ext hEq.symm)
      simp [hnot]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hin : (∑ xIn : InIdx r past,
      (if e.1.2 = xIn.1 then (1 : ℝ) else 0) * w (.inl (.inr (.inr xIn)))) =
      w (.inl (.inr (.inr ⟨e.1.2, Finset.mem_filter.mpr ⟨he.2.1, by have := he.2.2.1; omega⟩⟩)))
      := by
    rw [Finset.sum_eq_single ⟨e.1.2, Finset.mem_filter.mpr ⟨he.2.1, by have := he.2.2.1; omega⟩⟩]
    · simp
    · intro xIn _ hne
      have hnot : e.1.2 ≠ xIn.1 := fun hEq ↦ hne (Subtype.ext hEq.symm)
      simp [hnot]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hout, hin]

private theorem flowLP_dual_ep_eval (r : α → ℝ) (past : Fin M → Finset α)
    {SIdx : Type u} [Fintype SIdx] (normMatch : SIdx → PIdx past → Prop)
    [DecidableRel normMatch] (w : FlowRowIdx r past SIdx → ℝ) (p : PIdx past) :
    ((flowLPMatrix r past normMatch)ᵀ *ᵥ w) (.inr (.inl (.inl p))) =
      -w (.inl (.inl p)) + ∑ s : SIdx, (if normMatch s p then 1 else 0) * w (.inr (.inr s)) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, flowLPMatrix, Matrix.of_apply,
    Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  have hp : (∑ p' : PIdx past,
      (if p = p' then (-1 : ℝ) else 0) * w (.inl (.inl p'))) = -w (.inl (.inl p)) := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro p' _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hp]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : normMatch s p
  · simp [h]
  · simp [h]

private theorem flowLP_dual_em_eval (r : α → ℝ) (past : Fin M → Finset α)
    {SIdx : Type u} [Fintype SIdx] (normMatch : SIdx → PIdx past → Prop)
    [DecidableRel normMatch] (w : FlowRowIdx r past SIdx → ℝ) (p : PIdx past) :
    ((flowLPMatrix r past normMatch)ᵀ *ᵥ w) (.inr (.inl (.inr p))) =
      w (.inl (.inl p)) + ∑ s : SIdx, (if normMatch s p then 1 else 0) * w (.inr (.inr s)) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, flowLPMatrix, Matrix.of_apply,
    Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  have hp : (∑ p' : PIdx past,
      (if p = p' then (1 : ℝ) else 0) * w (.inl (.inl p'))) = w (.inl (.inl p)) := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro p' _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hp]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : normMatch s p
  · simp [h]
  · simp [h]

private theorem flowLP_dual_slack_eval (r : α → ℝ) (past : Fin M → Finset α)
    {SIdx : Type u} [Fintype SIdx] (normMatch : SIdx → PIdx past → Prop)
    (w : FlowRowIdx r past SIdx → ℝ) (s : SIdx) :
    ((flowLPMatrix r past normMatch)ᵀ *ᵥ w) (.inr (.inr s)) = w (.inr (.inr s)) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, flowLPMatrix, Matrix.of_apply,
    Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single s]
  · simp
  · intro s' _ hne; simp [Ne.symm hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private theorem flowLP_b_dotProduct_eq (r : α → ℝ) (past : Fin M → Finset α) (v : Fin M → α → ℝ)
    (eta : ℝ) {SIdx : Type u} [Fintype SIdx] (w : FlowRowIdx r past SIdx → ℝ) :
    flowLPRHS r past v eta SIdx ⬝ᵥ w =
      (∑ p : PIdx past, v p.1.1 p.1.2 * w (.inl (.inl p))) + w (.inr (.inl .unit)) +
      ∑ s : SIdx, eta * w (.inr (.inr s)) := by
  simp [dotProduct, flowLPRHS, Fintype.sum_sum_type, add_assoc]

private theorem flowLP_primal_rows_of_feasible [NeZero M] {r : α → ℝ} {past : Fin M → Finset α}
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ}
    {g : Fin M → α × ℝ → ℝ} {f : Fin M → α × ℝ → α × ℝ → ℝ} {eps : Fin M → α → ℝ}
    (hfeas : IsNestedRelaxedFlowFeasible r past v normKind eta g f eps)
    {SIdx : Type u} [Fintype SIdx] (normMatch : SIdx → PIdx past → Prop) [DecidableRel normMatch]
    (sVec : SIdx → ℝ) (hs0 : ∀ s, 0 ≤ sVec s)
    (hsEq : ∀ s : SIdx,
      (∑ p : PIdx past, if normMatch s p then |eps p.1.1 p.1.2| else 0) + sVec s = eta) :
    ∃ y : FlowPrimalIdx r past SIdx → ℝ,
      IsPrimalFeasible (flowLPMatrix r past normMatch)
        (flowLPRHS r past v eta SIdx) y ∧
      flowLPCost r past (fun _ ↦ 0) SIdx ⬝ᵥ y =
        nestedPenalizedLPObj r past (fun _ ↦ 0) g ∧
      ∀ pen : Fin M × α × ℝ → ℝ,
        flowLPCost r past pen SIdx ⬝ᵥ y = nestedPenalizedLPObj r past pen g := by
  classical
  obtain ⟨hg0, hf0, hg_supp, hf_supp, hmarg, hout, hin, hlast, _⟩ :=
    isNestedRelaxedFlowFeasible_iff.mp hfeas
  let y : FlowPrimalIdx r past SIdx → ℝ
    | .inl (.inl x) => g x.1.1 x.1.2
    | .inl (.inr e) => f e.1.1.1 e.1.1.2 e.1.2.2
    | .inr (.inl (.inl p)) => max (eps p.1.1 p.1.2) 0
    | .inr (.inl (.inr p)) => max (-eps p.1.1 p.1.2) 0
    | .inr (.inr s) => sVec s
  have hy0 : ∀ j, 0 ≤ y j := by
    rintro ((x | e) | ((p | p) | s))
    · exact hg0 x.1.1 x.1.2
    · exact hf0 e.1.1.1 e.1.1.2 e.1.2.2
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact hs0 s
  have hAy : flowLPMatrix r past normMatch *ᵥ y = flowLPRHS r past v eta SIdx := by
    funext row
    rcases row with (p | (xOut | xIn)) | (u | s)
    · simp only [Matrix.mulVec, dotProduct, flowLPMatrix, flowLPRHS, Matrix.of_apply,
        Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero]
      have h1 : (∑ x : VIdx r past,
          (if x.1.1 = p.1.1 ∧ x.1.2.1 = p.1.2 then (1 : ℝ) else 0) * y (.inl (.inl x))) =
          ∑ κ ∈ (past p.1.1).image r, g p.1.1 (p.1.2, κ) := by
        rw [← sum_VIdx_eq_sum_image_r r past p (fun x ↦ g x.1 x.2)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> simp [y]
      have h2 : (∑ p' : PIdx past,
          (if p' = p then (-1 : ℝ) else 0) * y (.inr (.inl (.inl p')))) =
          -max (eps p.1.1 p.1.2) 0 := by
        rw [Finset.sum_eq_single p]
        · simp [y]
        · intro p' _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have h3 : (∑ p' : PIdx past,
          (if p' = p then (1 : ℝ) else 0) * y (.inr (.inl (.inr p')))) =
          max (-eps p.1.1 p.1.2) 0 := by
        rw [Finset.sum_eq_single p]
        · simp [y]
        · intro p' _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hdiff : max (eps p.1.1 p.1.2) 0 - max (-eps p.1.1 p.1.2) 0 = eps p.1.1 p.1.2 := by
        rcases le_total 0 (eps p.1.1 p.1.2) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      rw [h1, h2, h3]
      linarith [hmarg p.1.1 p.1.2 (mem_activePastPairs.mp p.2)]
    · simp only [Matrix.mulVec, dotProduct, flowLPMatrix, flowLPRHS, Matrix.of_apply,
        Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero]
      have h1 : (∑ x : VIdx r past,
          (if x.1 = xOut.1 then (-1 : ℝ) else 0) * y (.inl (.inl x))) =
          -g xOut.1.1 xOut.1.2 := by
        rw [Finset.sum_eq_single ⟨xOut.1, (Finset.mem_filter.mp xOut.2).1⟩]
        · simp [y]
        · intro x _ hne
          have hne' : x.1 ≠ xOut.1 := fun hEq ↦ hne (Subtype.ext hEq)
          simp [hne']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have h2 : (∑ e : EIdx r past,
          (if e.1.1 = xOut.1 then (1 : ℝ) else 0) * y (.inl (.inr e))) =
          ∑ w ∈ nestedRevenueStateLayer r past
              ⟨xOut.1.1.val + 1, (Finset.mem_filter.mp xOut.2).2⟩,
            f xOut.1.1 xOut.1.2 w := by
        rw [← sum_EIdx_out_eq_sum_layer r past xOut f hf_supp]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        split_ifs <;> simp [y]
      rw [h1, h2, hout xOut.1.1 (Finset.mem_filter.mp xOut.2).2 xOut.1.2
        (mem_nestedRevenueStateLayer.mpr
          (mem_nestedRevenueStateVertices.mp (Finset.mem_filter.mp xOut.2).1))]
      ring
    · simp only [Matrix.mulVec, dotProduct, flowLPMatrix, flowLPRHS, Matrix.of_apply,
        Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero]
      have h1 : (∑ x : VIdx r past,
          (if x.1 = xIn.1 then (-1 : ℝ) else 0) * y (.inl (.inl x))) =
          -g xIn.1.1 xIn.1.2 := by
        rw [Finset.sum_eq_single ⟨xIn.1, (Finset.mem_filter.mp xIn.2).1⟩]
        · simp [y]
        · intro x _ hne
          have hne' : x.1 ≠ xIn.1 := fun hEq ↦ hne (Subtype.ext hEq)
          simp [hne']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have h2 : (∑ e : EIdx r past,
          (if e.1.2 = xIn.1 then (1 : ℝ) else 0) * y (.inl (.inr e))) =
          ∑ u ∈ nestedRevenueStateLayer r past
              ⟨xIn.1.1.val - 1, by have := (Finset.mem_filter.mp xIn.2).2; omega⟩,
            f ⟨xIn.1.1.val - 1, by have := (Finset.mem_filter.mp xIn.2).2; omega⟩ u xIn.1.2 := by
        rw [← sum_EIdx_in_eq_sum_layer r past xIn f hf_supp]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        split_ifs <;> simp [y]
      rw [h1, h2, hin xIn.1.1 (Finset.mem_filter.mp xIn.2).2 xIn.1.2
        (mem_nestedRevenueStateLayer.mpr
          (mem_nestedRevenueStateVertices.mp (Finset.mem_filter.mp xIn.2).1))]
      ring
    · cases u
      simp only [Matrix.mulVec, dotProduct, flowLPMatrix, flowLPRHS, Matrix.of_apply,
        Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero]
      have h1 : (∑ x : VIdx r past,
          (if x.1.1.val = M - 1 then (1 : ℝ) else 0) * y (.inl (.inl x))) =
          ∑ u ∈ nestedRevenueStateLayer r past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩,
            g ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ u := by
        rw [← sum_VIdx_eq_sum_layer_last r past (fun x ↦ g x.1 x.2)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> simp [y]
      rw [h1, hlast]
    · simp only [Matrix.mulVec, dotProduct, flowLPMatrix, flowLPRHS, Matrix.of_apply,
        Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add]
      have hs : (∑ s' : SIdx, (if s' = s then (1 : ℝ) else 0) * y (.inr (.inr s'))) = sVec s := by
        rw [Finset.sum_eq_single s]
        · simp [y]
        · intro s' _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hsum : (∑ p : PIdx past,
            (if normMatch s p then (1 : ℝ) else 0) * y (.inr (.inl (.inl p)))) +
          (∑ p : PIdx past,
            (if normMatch s p then (1 : ℝ) else 0) * y (.inr (.inl (.inr p)))) =
          ∑ p : PIdx past, if normMatch s p then |eps p.1.1 p.1.2| else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have habs : max (eps p.1.1 p.1.2) 0 + max (-eps p.1.1 p.1.2) 0 = |eps p.1.1 p.1.2| := by
          rcases le_total 0 (eps p.1.1 p.1.2) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
          · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
        by_cases hm : normMatch s p
        · simp [hm, y, habs]
        · simp [hm]
      rw [hs]
      have hgoal : (∑ x : PIdx past,
            (if normMatch s x then (1 : ℝ) else 0) * y (.inr (.inl (.inl x)))) +
          (∑ x : PIdx past,
            (if normMatch s x then (1 : ℝ) else 0) * y (.inr (.inl (.inr x)))) + sVec s = eta := by
        rw [hsum]
        exact hsEq s
      convert hgoal
  have hobj : ∀ pen : Fin M × α × ℝ → ℝ,
      flowLPCost r past pen SIdx ⬝ᵥ y =
        nestedPenalizedLPObj r past pen g := fun pen ↦ by
    rw [flowLPCost_dotProduct_eq]
    have hg_eq : (fun m u ↦
        if h : (m, u) ∈ nestedRevenueStateVertices r past then y (.inl (.inl ⟨(m, u), h⟩)) else 0)
        = g := by
      funext m u
      by_cases h : (m, u) ∈ nestedRevenueStateVertices r past
      · simp [y, h]
      · simp [h, hg_supp m u h]
    rw [hg_eq]
  exact ⟨y, ⟨hAy, hy0⟩, hobj _, hobj⟩

private theorem flowLP_decode_primal [NeZero M] {r : α → ℝ} {past : Fin M → Finset α}
    {v : Fin M → α → ℝ} {eta : ℝ} {SIdx : Type u} [Fintype SIdx]
    {normMatch : SIdx → PIdx past → Prop} [DecidableRel normMatch]
    {y : FlowPrimalIdx r past SIdx → ℝ}
    (hy : IsPrimalFeasible (flowLPMatrix r past normMatch)
      (flowLPRHS r past v eta SIdx) y) :
    let g : Fin M → α × ℝ → ℝ := fun m u ↦
      if h : (m, u) ∈ nestedRevenueStateVertices r past then y (.inl (.inl ⟨(m, u), h⟩)) else 0
    let f : Fin M → α × ℝ → α × ℝ → ℝ := fun m u w ↦
      if hm : m.val + 1 < M then
        if h : ((m, u), (⟨m.val + 1, hm⟩, w)) ∈ nestedRevenueStateEdges r past then
          y (.inl (.inr ⟨((m, u), (⟨m.val + 1, hm⟩, w)), h⟩))
        else 0
      else 0
    let eps : Fin M → α → ℝ := fun m i ↦
      if h : (m, i) ∈ activePastPairs past then
        y (.inr (.inl (.inl ⟨(m, i), h⟩))) - y (.inr (.inl (.inr ⟨(m, i), h⟩)))
      else 0
    (∀ m u, 0 ≤ g m u) ∧
    (∀ m u w, 0 ≤ f m u w) ∧
    (∀ m u, (m, u) ∉ nestedRevenueStateVertices r past → g m u = 0) ∧
    (∀ (m : Fin M) (hm : m.val + 1 < M) u w,
      ((m, u), (⟨m.val + 1, hm⟩, w)) ∉ nestedRevenueStateEdges r past → f m u w = 0) ∧
    (∀ (m : Fin M), ∀ i ∈ past m,
      (∑ κ ∈ (past m).image r, g m (i, κ)) - eps m i = v m i) ∧
    (∀ (m : Fin M) (hm : m.val + 1 < M), ∀ u ∈ nestedRevenueStateLayer r past m,
      ∑ w ∈ nestedRevenueStateLayer r past ⟨m.val + 1, hm⟩, f m u w = g m u) ∧
    (∀ (m : Fin M), 0 < m.val → ∀ w ∈ nestedRevenueStateLayer r past m,
      ∑ u ∈ nestedRevenueStateLayer r past ⟨m.val - 1, by omega⟩,
        f ⟨m.val - 1, by omega⟩ u w = g m w) ∧
    (∑ u ∈ nestedRevenueStateLayer r past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩,
      g ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ u = 1) ∧
    (∀ s : SIdx,
      ∑ p : PIdx past, (if normMatch s p then |eps p.1.1 p.1.2| else 0) ≤ eta) := by
  classical
  dsimp only
  let g : Fin M → α × ℝ → ℝ := fun m u ↦
    if h : (m, u) ∈ nestedRevenueStateVertices r past then y (.inl (.inl ⟨(m, u), h⟩)) else 0
  let f : Fin M → α × ℝ → α × ℝ → ℝ := fun m u w ↦
    if hm : m.val + 1 < M then
      if h : ((m, u), (⟨m.val + 1, hm⟩, w)) ∈ nestedRevenueStateEdges r past then
        y (.inl (.inr ⟨((m, u), (⟨m.val + 1, hm⟩, w)), h⟩))
      else 0
    else 0
  let eps : Fin M → α → ℝ := fun m i ↦
    if h : (m, i) ∈ activePastPairs past then
      y (.inr (.inl (.inl ⟨(m, i), h⟩))) - y (.inr (.inl (.inr ⟨(m, i), h⟩)))
    else 0
  have hf_supp : ∀ (m : Fin M) (hm : m.val + 1 < M) u w,
      ((m, u), (⟨m.val + 1, hm⟩, w)) ∉ nestedRevenueStateEdges r past → f m u w = 0 := by
    intro m hm u w hnot
    change (if hm' : m.val + 1 < M then
      if h : ((m, u), (⟨m.val + 1, hm'⟩, w)) ∈ nestedRevenueStateEdges r past then
        y (.inl (.inr ⟨((m, u), (⟨m.val + 1, hm'⟩, w)), h⟩))
      else 0
    else 0) = 0
    rw [dite_eq_left hm, dite_eq_right hnot]
  have hf_eval : ∀ e : EIdx r past, f e.1.1.1 e.1.1.2 e.1.2.2 = y (.inl (.inr e)) := by
    intro e
    have hstep := (mem_nestedRevenueStateEdges.mp e.2).2.2.1
    have hm : e.1.1.1.val + 1 < M := hstep ▸ e.1.2.1.isLt
    have hm_eq : (⟨e.1.1.1.val + 1, hm⟩ : Fin M) = e.1.2.1 := Fin.ext hstep.symm
    have he_eq : ((e.1.1.1, e.1.1.2), (⟨e.1.1.1.val + 1, hm⟩, e.1.2.2)) = e.1 :=
      Prod.ext rfl (Prod.ext hm_eq rfl)
    have hmem : ((e.1.1.1, e.1.1.2), (⟨e.1.1.1.val + 1, hm⟩, e.1.2.2)) ∈
        nestedRevenueStateEdges r past := by
      rw [he_eq]
      exact e.2
    change (if hm' : e.1.1.1.val + 1 < M then
      if h : ((e.1.1.1, e.1.1.2), (⟨e.1.1.1.val + 1, hm'⟩, e.1.2.2)) ∈
          nestedRevenueStateEdges r past then
        y (.inl (.inr ⟨((e.1.1.1, e.1.1.2), (⟨e.1.1.1.val + 1, hm'⟩, e.1.2.2)), h⟩))
      else 0
    else 0) = y (.inl (.inr e))
    rw [dite_eq_left hm, dite_eq_left hmem]
    exact congrArg (fun z : EIdx r past ↦ y (.inl (.inr z))) (Subtype.ext he_eq)
  refine ⟨?_, ?_, ?_, hf_supp, ?_, ?_, ?_, ?_, ?_⟩
  · intro m u
    split_ifs
    · exact hy.nonneg _
    · exact le_rfl
  · intro m u w
    split_ifs
    · exact hy.nonneg _
    · exact le_rfl
    · exact le_rfl
  · intro m u hnot; exact dite_eq_right hnot
  · intro m i hi
    let p : PIdx past := ⟨(m, i), mem_activePastPairs.mpr hi⟩
    have hrow := congrFun hy.mulVec_eq (.inl (.inl p))
    simp only [Matrix.mulVec, dotProduct, flowLPMatrix, flowLPRHS, Matrix.of_apply,
      Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero] at hrow
    have h1 : (∑ x : VIdx r past,
        (if x.1.1 = p.1.1 ∧ x.1.2.1 = p.1.2 then (1 : ℝ) else 0) * y (.inl (.inl x))) =
        ∑ κ ∈ (past m).image r, g m (i, κ) := by
      rw [← sum_VIdx_eq_sum_image_r r past p (fun x ↦ g x.1 x.2)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hgx : g x.1.1 x.1.2 = y (.inl (.inl x)) := dite_eq_left x.2
      rw [hgx]; split_ifs <;> simp
    have h2 : (∑ p' : PIdx past,
        (if p' = p then (-1 : ℝ) else 0) * y (.inr (.inl (.inl p')))) =
        -y (.inr (.inl (.inl p))) := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro p' _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have h3 : (∑ p' : PIdx past,
        (if p' = p then (1 : ℝ) else 0) * y (.inr (.inl (.inr p')))) =
        y (.inr (.inl (.inr p))) := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro p' _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have heps : eps m i = y (.inr (.inl (.inl p))) - y (.inr (.inl (.inr p))) :=
      dite_eq_left p.2
    rw [h1, h2, h3] at hrow
    linarith
  · intro m hm u hu
    have hV : (m, u) ∈ nestedRevenueStateVertices r past :=
      mem_nestedRevenueStateVertices.mpr (mem_nestedRevenueStateLayer.mp hu)
    let xOut : OutIdx r past := ⟨(m, u), Finset.mem_filter.mpr ⟨hV, hm⟩⟩
    have hrow := congrFun hy.mulVec_eq (.inl (.inr (.inl xOut)))
    simp only [Matrix.mulVec, dotProduct, flowLPMatrix, flowLPRHS, Matrix.of_apply,
      Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero] at hrow
    have h1 : (∑ x : VIdx r past,
        (if x.1 = xOut.1 then (-1 : ℝ) else 0) * y (.inl (.inl x))) = -g m u := by
      rw [Finset.sum_eq_single ⟨(m, u), hV⟩]
      · have hgx : g m u = y (.inl (.inl ⟨(m, u), hV⟩)) := dite_eq_left hV
        simp [hgx, xOut]
      · intro x _ hne
        have hne' : x.1 ≠ xOut.1 := fun hEq ↦ hne (Subtype.ext hEq)
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have h2 : (∑ e : EIdx r past,
        (if e.1.1 = xOut.1 then (1 : ℝ) else 0) * y (.inl (.inr e))) =
        ∑ w ∈ nestedRevenueStateLayer r past ⟨m.val + 1, hm⟩, f m u w := by
      rw [← sum_EIdx_out_eq_sum_layer r past xOut f hf_supp]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hf_eval e]; split_ifs <;> simp
    rw [h1, h2] at hrow
    linarith
  · intro m hm w hw
    have hV : (m, w) ∈ nestedRevenueStateVertices r past :=
      mem_nestedRevenueStateVertices.mpr (mem_nestedRevenueStateLayer.mp hw)
    let xIn : InIdx r past := ⟨(m, w), Finset.mem_filter.mpr ⟨hV, hm⟩⟩
    have hrow := congrFun hy.mulVec_eq (.inl (.inr (.inr xIn)))
    simp only [Matrix.mulVec, dotProduct, flowLPMatrix, flowLPRHS, Matrix.of_apply,
      Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero] at hrow
    have h1 : (∑ x : VIdx r past,
        (if x.1 = xIn.1 then (-1 : ℝ) else 0) * y (.inl (.inl x))) = -g m w := by
      rw [Finset.sum_eq_single ⟨(m, w), hV⟩]
      · have hgx : g m w = y (.inl (.inl ⟨(m, w), hV⟩)) := dite_eq_left hV
        simp [hgx, xIn]
      · intro x _ hne
        have hne' : x.1 ≠ xIn.1 := fun hEq ↦ hne (Subtype.ext hEq)
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have h2 : (∑ e : EIdx r past,
        (if e.1.2 = xIn.1 then (1 : ℝ) else 0) * y (.inl (.inr e))) =
        ∑ u ∈ nestedRevenueStateLayer r past ⟨m.val - 1, by omega⟩,
          f ⟨m.val - 1, by omega⟩ u w := by
      rw [← sum_EIdx_in_eq_sum_layer r past xIn f hf_supp]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hf_eval e]; split_ifs <;> simp
    rw [h1, h2] at hrow
    linarith
  · have hrow := congrFun hy.mulVec_eq (.inr (.inl .unit))
    simp only [Matrix.mulVec, dotProduct, flowLPMatrix, flowLPRHS, Matrix.of_apply,
      Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero] at hrow
    rw [← sum_VIdx_eq_sum_layer_last r past (fun x ↦ g x.1 x.2)]
    convert hrow using 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hgx : g x.1.1 x.1.2 = y (.inl (.inl x)) := dite_eq_left x.2
    rw [hgx]; split_ifs <;> simp
  · intro s
    change (∑ p : PIdx past, if normMatch s p then |eps p.1.1 p.1.2| else 0) ≤ eta
    have hrow := congrFun hy.mulVec_eq (.inr (.inr s))
    simp only [Matrix.mulVec, dotProduct, flowLPMatrix, flowLPRHS, Matrix.of_apply,
      Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add] at hrow
    have hs : (∑ s' : SIdx, (if s' = s then (1 : ℝ) else 0) * y (.inr (.inr s'))) =
        y (.inr (.inr s)) := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro s' _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hs] at hrow
    have hrow' : (∑ p : PIdx past,
          (if normMatch s p then (1 : ℝ) else 0) * y (.inr (.inl (.inl p)))) +
        (∑ p : PIdx past,
          (if normMatch s p then (1 : ℝ) else 0) * y (.inr (.inl (.inr p)))) +
        y (.inr (.inr s)) = eta := by
      convert hrow
    have hle : (∑ p : PIdx past, if normMatch s p then |eps p.1.1 p.1.2| else 0) ≤
        (∑ p : PIdx past,
          (if normMatch s p then (1 : ℝ) else 0) * y (.inr (.inl (.inl p)))) +
        (∑ p : PIdx past,
          (if normMatch s p then (1 : ℝ) else 0) * y (.inr (.inl (.inr p)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      by_cases h : normMatch s p
      · have heps : eps p.1.1 p.1.2 = y (.inr (.inl (.inl p))) - y (.inr (.inl (.inr p))) :=
          dite_eq_left p.2
        simp only [h, ↓reduceIte, one_mul, heps, abs_le]
        exact ⟨by linarith [hy.nonneg (.inr (.inl (.inl p))), hy.nonneg (.inr (.inl (.inr p)))],
          by linarith [hy.nonneg (.inr (.inl (.inl p))), hy.nonneg (.inr (.inl (.inr p)))]⟩
      · simp [h]
    linarith [hy.nonneg (.inr (.inr s))]

/-- Uniform lower bound on `nestedPenalizedLPObj` over all `IsNestedRelaxedFlowFeasible` flows. -/
theorem nestedPenalizedLPObj_bddBelow [NeZero M] (r : α → ℝ) (past : Fin M → Finset α)
    (v : Fin M → α → ℝ) (normKind : ErrNormKind) (eta : ℝ) (pen : Fin M × α × ℝ → ℝ) :
    ∃ δ : ℝ, ∀ g f eps, IsNestedRelaxedFlowFeasible r past v normKind eta g f eps →
      δ ≤ nestedPenalizedLPObj r past pen g := by
  let mLast : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩
  refine ⟨-(∑ u ∈ nestedRevenueStateLayer r past mLast, |u.2|) -
      (∑ x ∈ nestedRevenueStateVertices r past, |pen x|), fun g f eps hfeas ↦ ?_⟩
  rw [nestedPenalizedLPObj_def, nestedCompactLPObj_def]
  have hbound : ∀ (a t : ℝ), 0 ≤ t → t ≤ 1 → -|a| ≤ a * t := fun a t ht0 ht1 ↦ by
    have h1 : -|a| ≤ -(|a| * t) := neg_le_neg (by nlinarith [abs_nonneg a])
    have h2 : -(|a| * t) ≤ a * t := by
      have := neg_abs_le a
      nlinarith
    exact h1.trans h2
  have h1 : -(∑ u ∈ nestedRevenueStateLayer r past mLast, |u.2|) ≤
      ∑ u ∈ nestedRevenueStateLayer r past mLast, u.2 * g mLast u := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun u _ ↦
      hbound u.2 (g mLast u) ((isNestedRelaxedFlowFeasible_iff.mp hfeas).1 mLast u)
        (g_le_one_of_isNestedRelaxedFlowFeasible hfeas mLast u)
  have h2 : -(∑ x ∈ nestedRevenueStateVertices r past, |pen x|) ≤
      ∑ x ∈ nestedRevenueStateVertices r past, pen x * g x.1 x.2 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun x _ ↦
      hbound (pen x) (g x.1 x.2) ((isNestedRelaxedFlowFeasible_iff.mp hfeas).1 x.1 x.2)
        (g_le_one_of_isNestedRelaxedFlowFeasible hfeas x.1 x.2)
  linarith

/-- **Strong LP Duality (Simultaneous Primal-Dual Attainment) under `ℓ₁` Residual Error Norm**:
whenever `IsNestedRelaxedFlowFeasible` holds for some `(g, f, eps)` under `.l1`, there exist
simultaneously optimal primal and dual solutions attaining equal objective values. -/
theorem exists_penalizedFlowDual_eq_primal_l1 [NeZero M] {r : α → ℝ} {past : Fin M → Finset α}
    {v : Fin M → α → ℝ} {eta : ℝ} {pen : Fin M × α × ℝ → ℝ}
    (hfeas : ∃ g f eps, IsNestedRelaxedFlowFeasible r past v .l1 eta g f eps) :
    ∃ (g : Fin M → α × ℝ → ℝ) (f : Fin M → α × ℝ → α × ℝ → ℝ) (eps : Fin M → α → ℝ)
      (αv : Fin M → α → ℝ) (β γ : Fin M × α × ℝ → ℝ) (μ z : ℝ) (ζ : Fin M → α → ℝ),
      IsNestedRelaxedFlowFeasible r past v .l1 eta g f eps ∧
      IsPenalizedFlowDualFeasible r past .l1 pen αv β γ μ z ζ ∧
      (∀ g' f' eps', IsNestedRelaxedFlowFeasible r past v .l1 eta g' f' eps' →
        nestedPenalizedLPObj r past pen g ≤ nestedPenalizedLPObj r past pen g') ∧
      (∀ αv' β' γ' μ' z' ζ', IsPenalizedFlowDualFeasible r past .l1 pen αv' β' γ' μ' z' ζ' →
        penalizedFlowDualObj past v .l1 eta αv' μ' z' ζ' ≤
          penalizedFlowDualObj past v .l1 eta αv μ z ζ) ∧
      nestedPenalizedLPObj r past pen g = penalizedFlowDualObj past v .l1 eta αv μ z ζ := by
  classical
  let normMatch : PUnit.{u + 1} → PIdx past → Prop := fun _ _ ↦ True
  let A := flowLPMatrix r past normMatch
  let b := flowLPRHS r past v eta PUnit.{u + 1}
  let c := flowLPCost r past pen PUnit.{u + 1}
  have hencode : ∀ g f eps, IsNestedRelaxedFlowFeasible r past v .l1 eta g f eps →
      ∃ y, IsPrimalFeasible A b y ∧ c ⬝ᵥ y = nestedPenalizedLPObj r past pen g := by
    intro g f eps hf
    have hnorm : (∑ p : PIdx past, |eps p.1.1 p.1.2|) ≤ eta := by
      have := (isNestedRelaxedFlowFeasible_iff.mp hf).2.2.2.2.2.2.2.2
      rw [assortmentErrNorm_l1, ← Finset.sum_coe_sort (activePastPairs past)
        (fun p ↦ |eps p.1 p.2|)] at this
      exact this
    obtain ⟨y, hy, _, hobj⟩ := flowLP_primal_rows_of_feasible hf normMatch
      (fun _ ↦ eta - ∑ p : PIdx past, |eps p.1.1 p.1.2|)
      (fun _ ↦ sub_nonneg.mpr hnorm)
      (fun _ ↦ by simp only [normMatch, ↓reduceIte]; ring)
    exact ⟨y, hy, hobj pen⟩
  have hdecode : ∀ y, IsPrimalFeasible A b y →
      ∃ g f eps, IsNestedRelaxedFlowFeasible r past v .l1 eta g f eps ∧
        nestedPenalizedLPObj r past pen g = c ⬝ᵥ y := by
    intro y hy
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := flowLP_decode_primal hy
    refine ⟨_, _, _, isNestedRelaxedFlowFeasible_iff.mpr ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩,
      (flowLPCost_dotProduct_eq r past pen y).symm⟩
    rw [assortmentErrNorm_l1, ← Finset.sum_coe_sort (activePastPairs past)]
    simpa [normMatch] using h9 .unit
  have hP : ∃ y, IsPrimalFeasible A b y := by
    obtain ⟨g, f, eps, hf⟩ := hfeas
    obtain ⟨y, hy, _⟩ := hencode g f eps hf
    exact ⟨y, hy⟩
  have hbdd : BddBelow ((c ⬝ᵥ ·) '' {y | IsPrimalFeasible A b y}) := by
    obtain ⟨δ, hδ⟩ := nestedPenalizedLPObj_bddBelow r past v .l1 eta pen
    refine ⟨δ, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨g, f, eps, hf, hEq⟩ := hdecode y hy
    exact (hδ g f eps hf).trans_eq hEq
  obtain ⟨yStar, wStar, hyOpt, hwOpt, hEq⟩ :=
    exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow hP hbdd
  obtain ⟨gStar, fStar, epsStar, hgStar, hobjG⟩ := hdecode yStar hyOpt.isPrimalFeasible
  let αvStar : Fin M → α → ℝ := fun m i ↦
    if h : (m, i) ∈ activePastPairs past then wStar (.inl (.inl ⟨(m, i), h⟩)) else 0
  let βStar : Fin M × α × ℝ → ℝ := fun x ↦
    if h : x ∈ (nestedRevenueStateVertices r past).filter fun y ↦ y.1.val + 1 < M then
      wStar (.inl (.inr (.inl ⟨x, h⟩)))
    else 0
  let γStar : Fin M × α × ℝ → ℝ := fun x ↦
    if h : x ∈ (nestedRevenueStateVertices r past).filter fun y ↦ 0 < y.1.val then
      wStar (.inl (.inr (.inr ⟨x, h⟩)))
    else 0
  let μStar : ℝ := wStar (.inr (.inl .unit))
  let zStar : ℝ := -wStar (.inr (.inr .unit))
  have hwStar_feas :
      IsPenalizedFlowDualFeasible r past .l1 pen αvStar βStar γStar μStar zStar 0 := by
    rw [isPenalizedFlowDualFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      have hle := hwOpt.isDualFeasible.le (.inl (.inl ⟨x, hx⟩))
      rw [flowLP_dual_vertex_eval] at hle
      have hx_act : (x.1, x.2.1) ∈ activePastPairs past :=
        mem_activePastPairs.mpr (mem_nestedRevenueStateVertices.mp hx).1
      have hα : αvStar x.1 x.2.1 = wStar (.inl (.inl ⟨(x.1, x.2.1), hx_act⟩)) :=
        dite_eq_left hx_act
      have hβ : (if x.1.val + 1 < M then βStar x else 0) =
          if h : x.1.val + 1 < M then
            wStar (.inl (.inr (.inl ⟨x, Finset.mem_filter.mpr ⟨hx, h⟩⟩))) else 0 := by
        split_ifs with h
        · exact dite_eq_left (Finset.mem_filter.mpr ⟨hx, h⟩)
        · rfl
      have hγ : (if 0 < x.1.val then γStar x else 0) =
          if h : 0 < x.1.val then
            wStar (.inl (.inr (.inr ⟨x, Finset.mem_filter.mpr ⟨hx, h⟩⟩))) else 0 := by
        split_ifs with h
        · exact dite_eq_left (Finset.mem_filter.mpr ⟨hx, h⟩)
        · rfl
      rw [hα, hβ, hγ]
      simpa [c, flowLPCost, μStar] using hle
    · intro e he
      have hle := hwOpt.isDualFeasible.le (.inl (.inr ⟨e, he⟩))
      rw [flowLP_dual_edge_eval] at hle
      have he' := mem_nestedRevenueStateEdges.mp he
      have hm1 : e.1.1.val + 1 < M := he'.2.2.1 ▸ e.2.1.isLt
      have hm2 : 0 < e.2.1.val := by have := he'.2.2.1; omega
      have hβ : βStar e.1 =
          wStar (.inl (.inr (.inl ⟨e.1, Finset.mem_filter.mpr ⟨he'.1, hm1⟩⟩))) :=
        dite_eq_left (Finset.mem_filter.mpr ⟨he'.1, hm1⟩)
      have hγ : γStar e.2 =
          wStar (.inl (.inr (.inr ⟨e.2, Finset.mem_filter.mpr ⟨he'.2.1, hm2⟩⟩))) :=
        dite_eq_left (Finset.mem_filter.mpr ⟨he'.2.1, hm2⟩)
      rw [hβ, hγ]
      simpa [c, flowLPCost] using hle
    · have hle := hwOpt.isDualFeasible.le (.inr (.inr .unit))
      rw [flowLP_dual_slack_eval] at hle
      simp only [c, flowLPCost] at hle
      linarith [show zStar = -wStar (.inr (.inr .unit)) from rfl]
    · intro m i hi
      let p : PIdx past := ⟨(m, i), mem_activePastPairs.mpr hi⟩
      have hep := hwOpt.isDualFeasible.le (.inr (.inl (.inl p)))
      have hem := hwOpt.isDualFeasible.le (.inr (.inl (.inr p)))
      rw [flowLP_dual_ep_eval] at hep
      rw [flowLP_dual_em_eval] at hem
      have hsum_s : (∑ s : PUnit.{u + 1},
          (if normMatch s p then (1 : ℝ) else 0) * wStar (.inr (.inr s))) =
          wStar (.inr (.inr .unit)) := by
        simp [normMatch]
      rw [hsum_s] at hep hem
      simp only [c, flowLPCost] at hep hem
      have hα : αvStar m i = wStar (.inl (.inl p)) := dite_eq_left p.2
      constructor <;> linarith [show zStar = -wStar (.inr (.inr .unit)) from rfl]
  have hobjW : penalizedFlowDualObj past v .l1 eta αvStar μStar zStar 0 = b ⬝ᵥ wStar := by
    rw [penalizedFlowDualObj_l1, flowLP_b_dotProduct_eq,
      ← Finset.sum_coe_sort (activePastPairs past) (fun p ↦ v p.1 p.2 * αvStar p.1 p.2)]
    simp only [Fintype.sum_unique]
    have hsum : (∑ p : PIdx past, v p.1.1 p.1.2 * αvStar p.1.1 p.1.2) =
        ∑ p : PIdx past, v p.1.1 p.1.2 * wStar (.inl (.inl p)) :=
      Finset.sum_congr rfl fun p _ ↦ by
        rw [show αvStar p.1.1 p.1.2 = wStar (.inl (.inl p)) from dite_eq_left p.2]
    rw [hsum]
    dsimp [μStar, zStar]
    ring
  have hdual_encode : ∀ αv' β' γ' μ' z' ζ',
      IsPenalizedFlowDualFeasible r past .l1 pen αv' β' γ' μ' z' ζ' →
      ∃ w', IsDualFeasible A c w' ∧
        b ⬝ᵥ w' = penalizedFlowDualObj past v .l1 eta αv' μ' z' ζ' := by
    intro αv' β' γ' μ' z' ζ' hd
    rw [isPenalizedFlowDualFeasible_iff] at hd
    let w' : FlowRowIdx r past PUnit.{u + 1} → ℝ
      | .inl (.inl p) => αv' p.1.1 p.1.2
      | .inl (.inr (.inl xOut)) => β' xOut.1
      | .inl (.inr (.inr xIn)) => γ' xIn.1
      | .inr (.inl .unit) => μ'
      | .inr (.inr .unit) => -z'
    refine ⟨w', ?_, ?_⟩
    · rintro ((x | e) | ((p | p) | u))
      · rw [flowLP_dual_vertex_eval]
        simpa [w', c, flowLPCost] using hd.1 x.1 x.2
      · rw [flowLP_dual_edge_eval]
        simpa [w', c, flowLPCost] using hd.2.1 e.1 e.2
      · rw [flowLP_dual_ep_eval]
        have hsum_s : (∑ s : PUnit.{u + 1},
            (if normMatch s p then (1 : ℝ) else 0) * w' (.inr (.inr s))) = -z' := by
          simp [normMatch, w']
        rw [hsum_s]
        simp only [w', c, flowLPCost]
        linarith [(hd.2.2.2 p.1.1 p.1.2 (mem_activePastPairs.mp p.2)).1]
      · rw [flowLP_dual_em_eval]
        have hsum_s : (∑ s : PUnit.{u + 1},
            (if normMatch s p then (1 : ℝ) else 0) * w' (.inr (.inr s))) = -z' := by
          simp [normMatch, w']
        rw [hsum_s]
        simp only [w', c, flowLPCost]
        linarith [(hd.2.2.2 p.1.1 p.1.2 (mem_activePastPairs.mp p.2)).2]
      · cases u
        rw [flowLP_dual_slack_eval]
        simp only [w', c, flowLPCost]
        linarith [hd.2.2.1]
    · rw [flowLP_b_dotProduct_eq, penalizedFlowDualObj_l1,
        ← Finset.sum_coe_sort (activePastPairs past) (fun p ↦ v p.1 p.2 * αv' p.1 p.2)]
      simp only [w', Fintype.sum_unique]
      ring
  refine ⟨gStar, fStar, epsStar, αvStar, βStar, γStar, μStar, zStar, 0,
    hgStar, hwStar_feas, ?_, ?_, ?_⟩
  · intro g' f' eps' hf'
    obtain ⟨y', hy', hobj'⟩ := hencode g' f' eps' hf'
    rw [hobjG, ← hobj']
    exact hyOpt.le_dotProduct hy'
  · intro αv' β' γ' μ' z' ζ' hd'
    obtain ⟨w', hw', hobj'⟩ := hdual_encode αv' β' γ' μ' z' ζ' hd'
    rw [hobjW, ← hobj']
    exact hwOpt.dotProduct_le hw'
  · rw [hobjG, hobjW, hEq]

/-- **Strong LP Duality (Simultaneous Primal-Dual Attainment) under `ℓ∞` Residual Error Norm**:
for `0 ≤ eta`, whenever `IsNestedRelaxedFlowFeasible` holds for some `(g, f, eps)` under `.lInf`,
there exist simultaneously optimal primal and dual solutions attaining equal objective values. -/
theorem exists_penalizedFlowDual_eq_primal_lInf [NeZero M] {r : α → ℝ} {past : Fin M → Finset α}
    {v : Fin M → α → ℝ} {eta : ℝ} {pen : Fin M × α × ℝ → ℝ} (heta : 0 ≤ eta)
    (hfeas : ∃ g f eps, IsNestedRelaxedFlowFeasible r past v .lInf eta g f eps) :
    ∃ (g : Fin M → α × ℝ → ℝ) (f : Fin M → α × ℝ → α × ℝ → ℝ) (eps : Fin M → α → ℝ)
      (αv : Fin M → α → ℝ) (β γ : Fin M × α × ℝ → ℝ) (μ z : ℝ) (ζ : Fin M → α → ℝ),
      IsNestedRelaxedFlowFeasible r past v .lInf eta g f eps ∧
      IsPenalizedFlowDualFeasible r past .lInf pen αv β γ μ z ζ ∧
      (∀ g' f' eps', IsNestedRelaxedFlowFeasible r past v .lInf eta g' f' eps' →
        nestedPenalizedLPObj r past pen g ≤ nestedPenalizedLPObj r past pen g') ∧
      (∀ αv' β' γ' μ' z' ζ', IsPenalizedFlowDualFeasible r past .lInf pen αv' β' γ' μ' z' ζ' →
        penalizedFlowDualObj past v .lInf eta αv' μ' z' ζ' ≤
          penalizedFlowDualObj past v .lInf eta αv μ z ζ) ∧
      nestedPenalizedLPObj r past pen g = penalizedFlowDualObj past v .lInf eta αv μ z ζ := by
  classical
  let normMatch : PIdx past → PIdx past → Prop := fun s p ↦ s = p
  let A := flowLPMatrix r past normMatch
  let b := flowLPRHS r past v eta (PIdx past)
  let c := flowLPCost r past pen (PIdx past)
  have hencode : ∀ g f eps, IsNestedRelaxedFlowFeasible r past v .lInf eta g f eps →
      ∃ y, IsPrimalFeasible A b y ∧ c ⬝ᵥ y = nestedPenalizedLPObj r past pen g := by
    intro g f eps hf
    have hnorm : ∀ p : PIdx past, |eps p.1.1 p.1.2| ≤ eta := fun p ↦ by
      have hle := (isNestedRelaxedFlowFeasible_iff.mp hf).2.2.2.2.2.2.2.2
      rw [assortmentErrNorm_lInf] at hle
      have hne : (activePastPairs past).Nonempty := ⟨p.1, p.2⟩
      rw [dite_eq_left hne] at hle
      exact (Finset.le_sup' (fun q : Fin M × α ↦ |eps q.1 q.2|) p.2).trans hle
    obtain ⟨y, hy, _, hobj⟩ := flowLP_primal_rows_of_feasible hf normMatch
      (fun p ↦ eta - |eps p.1.1 p.1.2|)
      (fun p ↦ sub_nonneg.mpr (hnorm p))
      (fun s ↦ by
        have hsum : (∑ p : PIdx past, if normMatch s p then |eps p.1.1 p.1.2| else 0) =
            |eps s.1.1 s.1.2| := by
          rw [Finset.sum_eq_single s]
          · simp [normMatch]
          · intro p _ hne; simp [normMatch, Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hgoal : (∑ p : PIdx past, if normMatch s p then |eps p.1.1 p.1.2| else 0) +
            (eta - |eps s.1.1 s.1.2|) = eta := by
          rw [hsum]; ring
        convert hgoal)
    exact ⟨y, hy, hobj pen⟩
  have hdecode : ∀ y, IsPrimalFeasible A b y →
      ∃ g f eps, IsNestedRelaxedFlowFeasible r past v .lInf eta g f eps ∧
        nestedPenalizedLPObj r past pen g = c ⬝ᵥ y := by
    intro y hy
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := flowLP_decode_primal hy
    refine ⟨_, _, _, isNestedRelaxedFlowFeasible_iff.mpr ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩,
      (flowLPCost_dotProduct_eq r past pen y).symm⟩
    rw [assortmentErrNorm_lInf]
    split_ifs with hne
    · refine Finset.sup'_le hne _ fun p hp ↦ ?_
      have hs := h9 ⟨p, hp⟩
      have hsum : (∑ q : PIdx past,
          if normMatch ⟨p, hp⟩ q then
            |if h : q.1 ∈ activePastPairs past then
              y (.inr (.inl (.inl ⟨q.1, h⟩))) - y (.inr (.inl (.inr ⟨q.1, h⟩))) else 0|
          else 0) =
          |if h : p ∈ activePastPairs past then
            y (.inr (.inl (.inl ⟨p, h⟩))) - y (.inr (.inl (.inr ⟨p, h⟩))) else 0| := by
        rw [Finset.sum_eq_single ⟨p, hp⟩]
        · simp [normMatch]
        · intro q _ hne'; simp [normMatch, Ne.symm hne']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      exact hsum ▸ hs
    · exact heta
  have hP : ∃ y, IsPrimalFeasible A b y := by
    obtain ⟨g, f, eps, hf⟩ := hfeas
    obtain ⟨y, hy, _⟩ := hencode g f eps hf
    exact ⟨y, hy⟩
  have hbdd : BddBelow ((c ⬝ᵥ ·) '' {y | IsPrimalFeasible A b y}) := by
    obtain ⟨δ, hδ⟩ := nestedPenalizedLPObj_bddBelow r past v .lInf eta pen
    refine ⟨δ, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨g, f, eps, hf, hEq⟩ := hdecode y hy
    exact (hδ g f eps hf).trans_eq hEq
  obtain ⟨yStar, wStar, hyOpt, hwOpt, hEq⟩ :=
    exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow hP hbdd
  obtain ⟨gStar, fStar, epsStar, hgStar, hobjG⟩ := hdecode yStar hyOpt.isPrimalFeasible
  let αvStar : Fin M → α → ℝ := fun m i ↦
    if h : (m, i) ∈ activePastPairs past then wStar (.inl (.inl ⟨(m, i), h⟩)) else 0
  let βStar : Fin M × α × ℝ → ℝ := fun x ↦
    if h : x ∈ (nestedRevenueStateVertices r past).filter fun y ↦ y.1.val + 1 < M then
      wStar (.inl (.inr (.inl ⟨x, h⟩)))
    else 0
  let γStar : Fin M × α × ℝ → ℝ := fun x ↦
    if h : x ∈ (nestedRevenueStateVertices r past).filter fun y ↦ 0 < y.1.val then
      wStar (.inl (.inr (.inr ⟨x, h⟩)))
    else 0
  let μStar : ℝ := wStar (.inr (.inl .unit))
  let ζStar : Fin M → α → ℝ := fun m i ↦
    if h : (m, i) ∈ activePastPairs past then -wStar (.inr (.inr ⟨(m, i), h⟩)) else 0
  have hwStar_feas : IsPenalizedFlowDualFeasible r past .lInf pen αvStar βStar γStar μStar 0 ζStar
      := by
    rw [isPenalizedFlowDualFeasible_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hle := hwOpt.isDualFeasible.le (.inl (.inl ⟨x, hx⟩))
      rw [flowLP_dual_vertex_eval] at hle
      have hx_act : (x.1, x.2.1) ∈ activePastPairs past :=
        mem_activePastPairs.mpr (mem_nestedRevenueStateVertices.mp hx).1
      have hα : αvStar x.1 x.2.1 = wStar (.inl (.inl ⟨(x.1, x.2.1), hx_act⟩)) :=
        dite_eq_left hx_act
      have hβ : (if x.1.val + 1 < M then βStar x else 0) =
          if h : x.1.val + 1 < M then
            wStar (.inl (.inr (.inl ⟨x, Finset.mem_filter.mpr ⟨hx, h⟩⟩))) else 0 := by
        split_ifs with h
        · exact dite_eq_left (Finset.mem_filter.mpr ⟨hx, h⟩)
        · rfl
      have hγ : (if 0 < x.1.val then γStar x else 0) =
          if h : 0 < x.1.val then
            wStar (.inl (.inr (.inr ⟨x, Finset.mem_filter.mpr ⟨hx, h⟩⟩))) else 0 := by
        split_ifs with h
        · exact dite_eq_left (Finset.mem_filter.mpr ⟨hx, h⟩)
        · rfl
      rw [hα, hβ, hγ]
      simpa [c, flowLPCost, μStar] using hle
    · intro e he
      have hle := hwOpt.isDualFeasible.le (.inl (.inr ⟨e, he⟩))
      rw [flowLP_dual_edge_eval] at hle
      have he' := mem_nestedRevenueStateEdges.mp he
      have hm1 : e.1.1.val + 1 < M := he'.2.2.1 ▸ e.2.1.isLt
      have hm2 : 0 < e.2.1.val := by have := he'.2.2.1; omega
      have hβ : βStar e.1 =
          wStar (.inl (.inr (.inl ⟨e.1, Finset.mem_filter.mpr ⟨he'.1, hm1⟩⟩))) :=
        dite_eq_left (Finset.mem_filter.mpr ⟨he'.1, hm1⟩)
      have hγ : γStar e.2 =
          wStar (.inl (.inr (.inr ⟨e.2, Finset.mem_filter.mpr ⟨he'.2.1, hm2⟩⟩))) :=
        dite_eq_left (Finset.mem_filter.mpr ⟨he'.2.1, hm2⟩)
      rw [hβ, hγ]
      simpa [c, flowLPCost] using hle
    · intro m i hi
      let p : PIdx past := ⟨(m, i), mem_activePastPairs.mpr hi⟩
      have hsl := hwOpt.isDualFeasible.le (.inr (.inr p))
      have hep := hwOpt.isDualFeasible.le (.inr (.inl (.inl p)))
      have hem := hwOpt.isDualFeasible.le (.inr (.inl (.inr p)))
      rw [flowLP_dual_slack_eval] at hsl
      rw [flowLP_dual_ep_eval] at hep
      rw [flowLP_dual_em_eval] at hem
      have hsum_s : (∑ s : PIdx past,
        (if normMatch s p then (1 : ℝ) else 0) * wStar (.inr (.inr s)))
          = wStar (.inr (.inr p)) := by
        rw [Finset.sum_eq_single p]
        · simp [normMatch]
        · intro s _ hne; simp [normMatch, hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hsum_s] at hep hem
      simp only [c, flowLPCost] at hsl hep hem
      have hα : αvStar m i = wStar (.inl (.inl p)) := dite_eq_left p.2
      have hζ : ζStar m i = -wStar (.inr (.inr p)) := dite_eq_left p.2
      refine ⟨by linarith, by linarith, by linarith⟩
  have hobjW : penalizedFlowDualObj past v .lInf eta αvStar μStar 0 ζStar = b ⬝ᵥ wStar := by
    rw [penalizedFlowDualObj_lInf, flowLP_b_dotProduct_eq,
      ← Finset.sum_coe_sort (activePastPairs past) (fun p ↦ v p.1 p.2 * αvStar p.1 p.2),
      ← Finset.sum_coe_sort (activePastPairs past) (fun p ↦ ζStar p.1 p.2)]
    have hsum1 : (∑ p : PIdx past, v p.1.1 p.1.2 * αvStar p.1.1 p.1.2) =
        ∑ p : PIdx past, v p.1.1 p.1.2 * wStar (.inl (.inl p)) :=
      Finset.sum_congr rfl fun p _ ↦ by
        rw [show αvStar p.1.1 p.1.2 = wStar (.inl (.inl p)) from dite_eq_left p.2]
    have hsum2 : (∑ p : PIdx past, eta * ζStar p.1.1 p.1.2) =
        ∑ p : PIdx past, -(eta * wStar (.inr (.inr p))) :=
      Finset.sum_congr rfl fun p _ ↦ by
        rw [show ζStar p.1.1 p.1.2 = -wStar (.inr (.inr p)) from dite_eq_left p.2]
        ring
    rw [hsum1, Finset.mul_sum, hsum2, Finset.sum_neg_distrib]
    dsimp [μStar]
    ring
  have hdual_encode : ∀ αv' β' γ' μ' z' ζ',
      IsPenalizedFlowDualFeasible r past .lInf pen αv' β' γ' μ' z' ζ' →
      ∃ w', IsDualFeasible A c w' ∧
        b ⬝ᵥ w' = penalizedFlowDualObj past v .lInf eta αv' μ' z' ζ' := by
    intro αv' β' γ' μ' z' ζ' hd
    rw [isPenalizedFlowDualFeasible_iff] at hd
    let w' : FlowRowIdx r past (PIdx past) → ℝ
      | .inl (.inl p) => αv' p.1.1 p.1.2
      | .inl (.inr (.inl xOut)) => β' xOut.1
      | .inl (.inr (.inr xIn)) => γ' xIn.1
      | .inr (.inl .unit) => μ'
      | .inr (.inr p) => -ζ' p.1.1 p.1.2
    refine ⟨w', ?_, ?_⟩
    · rintro ((x | e) | ((p | p) | s))
      · rw [flowLP_dual_vertex_eval]
        simpa [w', c, flowLPCost] using hd.1 x.1 x.2
      · rw [flowLP_dual_edge_eval]
        simpa [w', c, flowLPCost] using hd.2.1 e.1 e.2
      · rw [flowLP_dual_ep_eval]
        have hsum_s : (∑ s : PIdx past, (if normMatch s p then (1 : ℝ) else 0) * w' (.inr (.inr s)))
            = -ζ' p.1.1 p.1.2 := by
          rw [Finset.sum_eq_single p]
          · simp [normMatch, w']
          · intro s _ hne; simp [normMatch, hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [hsum_s]
        simp only [w', c, flowLPCost]
        linarith [(hd.2.2 p.1.1 p.1.2 (mem_activePastPairs.mp p.2)).2.1]
      · rw [flowLP_dual_em_eval]
        have hsum_s : (∑ s : PIdx past, (if normMatch s p then (1 : ℝ) else 0) * w' (.inr (.inr s)))
            = -ζ' p.1.1 p.1.2 := by
          rw [Finset.sum_eq_single p]
          · simp [normMatch, w']
          · intro s _ hne; simp [normMatch, hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [hsum_s]
        simp only [w', c, flowLPCost]
        linarith [(hd.2.2 p.1.1 p.1.2 (mem_activePastPairs.mp p.2)).2.2]
      · rw [flowLP_dual_slack_eval]
        simp only [w', c, flowLPCost]
        linarith [(hd.2.2 s.1.1 s.1.2 (mem_activePastPairs.mp s.2)).1]
    · rw [flowLP_b_dotProduct_eq, penalizedFlowDualObj_lInf,
        ← Finset.sum_coe_sort (activePastPairs past) (fun p ↦ v p.1 p.2 * αv' p.1 p.2),
        ← Finset.sum_coe_sort (activePastPairs past) (fun p ↦ ζ' p.1 p.2)]
      simp only [w']
      have hsum2 : ∑ p : PIdx past, eta * -ζ' p.1.1 p.1.2 =
          -(eta * ∑ p : PIdx past, ζ' p.1.1 p.1.2) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
  refine ⟨gStar, fStar, epsStar, αvStar, βStar, γStar, μStar, 0, ζStar,
    hgStar, hwStar_feas, ?_, ?_, ?_⟩
  · intro g' f' eps' hf'
    obtain ⟨y', hy', hobj'⟩ := hencode g' f' eps' hf'
    rw [hobjG, ← hobj']
    exact hyOpt.le_dotProduct hy'
  · intro αv' β' γ' μ' z' ζ' hd'
    obtain ⟨w', hw', hobj'⟩ := hdual_encode αv' β' γ' μ' z' ζ' hd'
    rw [hobjW, ← hobj']
    exact hwOpt.dotProduct_le hw'
  · rw [hobjG, hobjW, hEq]

end StandardFormEncoding

/-! ### 4. Positive `Fin 2` Witness for `.l1` and `.lInf` Strong Duality -/

section Witnesses

/-- Concrete non-degenerate `Fin 2` witness instantiating both
`exists_penalizedFlowDual_eq_primal_l1` and `exists_penalizedFlowDual_eq_primal_lInf` on a
2-stage nested assortment instance (`r = ![0, 1]`, `past = ![{0}, {0, 1}]`, `eta = 1 / 4`,
`pen = 0`) derived from `rankingChoiceProb` of the uniform ranking distribution. -/
theorem nestedFlowForm_fin2_witness :
    let r : Fin 2 → ℝ := ![0, 1]
    let past : Fin 2 → Finset (Fin 2) := ![{0}, {0, 1}]
    let lam₀ : Equiv.Perm (Fin 2) → ℝ := fun _ ↦ 1 / 2
    let v : Fin 2 → Fin 2 → ℝ := fun m i ↦ rankingChoiceProb lam₀ (past m) i
    (∃ g f eps αv β γ μ z ζ,
      IsNestedRelaxedFlowFeasible r past v .l1 (1 / 4) g f eps ∧
      IsPenalizedFlowDualFeasible r past .l1 (fun _ ↦ (0 : ℝ)) αv β γ μ z ζ ∧
      (∀ g' f' eps', IsNestedRelaxedFlowFeasible r past v .l1 (1 / 4) g' f' eps' →
        nestedPenalizedLPObj r past (fun _ ↦ (0 : ℝ)) g ≤
          nestedPenalizedLPObj r past (fun _ ↦ (0 : ℝ)) g') ∧
      (∀ αv' β' γ' μ' z' ζ',
        IsPenalizedFlowDualFeasible r past .l1 (fun _ ↦ (0 : ℝ)) αv' β' γ' μ' z' ζ' →
        penalizedFlowDualObj past v .l1 (1 / 4) αv' μ' z' ζ' ≤
          penalizedFlowDualObj past v .l1 (1 / 4) αv μ z ζ) ∧
      nestedPenalizedLPObj r past (fun _ ↦ (0 : ℝ)) g =
        penalizedFlowDualObj past v .l1 (1 / 4) αv μ z ζ) ∧
    (∃ g f eps αv β γ μ z ζ,
      IsNestedRelaxedFlowFeasible r past v .lInf (1 / 4) g f eps ∧
      IsPenalizedFlowDualFeasible r past .lInf (fun _ ↦ (0 : ℝ)) αv β γ μ z ζ ∧
      (∀ g' f' eps', IsNestedRelaxedFlowFeasible r past v .lInf (1 / 4) g' f' eps' →
        nestedPenalizedLPObj r past (fun _ ↦ (0 : ℝ)) g ≤
          nestedPenalizedLPObj r past (fun _ ↦ (0 : ℝ)) g') ∧
      (∀ αv' β' γ' μ' z' ζ',
        IsPenalizedFlowDualFeasible r past .lInf (fun _ ↦ (0 : ℝ)) αv' β' γ' μ' z' ζ' →
        penalizedFlowDualObj past v .lInf (1 / 4) αv' μ' z' ζ' ≤
          penalizedFlowDualObj past v .lInf (1 / 4) αv μ z ζ) ∧
      nestedPenalizedLPObj r past (fun _ ↦ (0 : ℝ)) g =
        penalizedFlowDualObj past v .lInf (1 / 4) αv μ z ζ) := by
  classical
  intro r past lam₀ v
  have hr_inj : Function.Injective r := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [r] at hab ⊢
  have hnest : IsNestedAssortmentFamily past := by
    rw [isNestedAssortmentFamily_iff]; decide
  have hpast_univ : past ⟨1, by decide⟩ = Finset.univ := by decide
  have hS1 : (({0, 1} : Finset (Fin 2)) ∩ past ⟨0, by decide⟩).Nonempty := ⟨0, by decide⟩
  have hlam₀ : IsProbDist lam₀ := by
    rw [isProbDist_iff]
    refine ⟨fun _ ↦ by dsimp [lam₀]; norm_num, ?_⟩
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
        {1, Equiv.swap (0 : Fin 2) 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    norm_num [lam₀]
  have hfeas_fn : ∀ nk : ErrNormKind,
      ∃ g f eps, IsNestedRelaxedFlowFeasible r past v nk (1 / 4) g f eps := by
    intro nk
    have hU : (rankingAmbiguitySet past v nk (1 / 4)).Nonempty := by
      refine ⟨lam₀, (mem_rankingAmbiguitySet_iff_norm_sub_le).mpr ⟨hlam₀, ?_⟩⟩
      have hsub : (fun m i ↦ rankingChoiceProb lam₀ (past m) i - v m i) = 0 := by
        ext m i; simp [v]
      rw [hsub, assortmentErrNorm_zero]; norm_num
    obtain ⟨g, f, eps, hg, _⟩ :=
      exists_isNestedCompactLPFeasible_eq_worstCaseAssortmentRevenue hr_inj hnest hpast_univ hU hS1
    exact ⟨g, f, eps, (isNestedCompactLPFeasible_iff.mp hg).1⟩
  exact ⟨exists_penalizedFlowDual_eq_primal_l1 (hfeas_fn .l1),
    exists_penalizedFlowDual_eq_primal_lInf (by norm_num) (hfeas_fn .lInf)⟩

end Witnesses

end Optimization
