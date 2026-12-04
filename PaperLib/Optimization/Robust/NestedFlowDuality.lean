/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Robust.NestedAssortmentLP
public import PaperLib.Optimization.Robust.NestedAssortmentPenalty

import PaperLib.Optimization.Robust.NestedFlowForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weak and Strong Linear Programming Duality for Penalized Nested Assortment Flows

This module establishes weak and strong LP duality for the penalized layered-flow relaxation on
the nested revenue-state DAG `(nestedRevenueStateVertices r past, nestedRevenueStateEdges r past)`,
both for general tolerance `0 ≤ eta` (`Optimization.penalizedFlow_weak_duality`,
`Optimization.exists_penalizedFlowDual_eq_primal`,
`Optimization.sInf_nestedPenalizedLP_eq_sSup_dual`) and for the simplified zero-tolerance
(`η = 0`) dual (`Optimization.penalizedFlowZero_weak_duality`,
`Optimization.exists_penalizedFlowDualZero_eq_primal`,
`Optimization.sInf_nestedPenalizedLP_zero_eq_sSup_dualZero`).

## Main declarations

* `Optimization.penalizedFlow_weak_duality`: weak duality for `IsNestedRelaxedFlowFeasible`
  and `IsPenalizedFlowDualFeasible` across both `.l1` and `.lInf` residual norms.
* `Optimization.exists_penalizedFlowDual_eq_primal`: simultaneous primal-dual optimal attainment
  with zero duality gap for arbitrary `normKind` and `0 ≤ eta`.
* `Optimization.sInf_nestedPenalizedLP_eq_sSup_dual`: `sInf = sSup` strong duality identity.
* `Optimization.sum_last_eq_one_of_isNestedRelaxedFlowFeasible_zero`: at `η = 0`, observed
  terminal-stage probabilities sum to `1`.
* `Optimization.penalizedFlowZero_weak_duality`: weak duality for the simplified `(αv, β, γ)` dual.
* `Optimization.exists_penalizedFlowDualZero_eq_primal`: simultaneous attainment for the
  simplified zero-tolerance dual.
* `Optimization.sInf_nestedPenalizedLP_zero_eq_sSup_dualZero`: `sInf = sSup` at `η = 0`.
* `Optimization.penalizedFlowDuality_fin2_witness`: non-degenerate `Fin 2` positive and negative
  duality witness.

## Verification

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators

namespace Optimization

open ProbabilityTheory

section PenalizedFlowDuality

universe u

variable {α : Type u} [DecidableEq α] {M : ℕ}

private abbrev VIdx (r : α → ℝ) (past : Fin M → Finset α) :=
  {x : Fin M × α × ℝ // x ∈ nestedRevenueStateVertices r past}

private abbrev EIdx (r : α → ℝ) (past : Fin M → Finset α) :=
  {e : (Fin M × α × ℝ) × (Fin M × α × ℝ) // e ∈ nestedRevenueStateEdges r past}

private abbrev OutIdx (r : α → ℝ) (past : Fin M → Finset α) :=
  {x : Fin M × α × ℝ //
    x ∈ (nestedRevenueStateVertices r past).filter fun y ↦ y.1.val + 1 < M}

private abbrev InIdx (r : α → ℝ) (past : Fin M → Finset α) :=
  {x : Fin M × α × ℝ //
    x ∈ (nestedRevenueStateVertices r past).filter fun y ↦ 0 < y.1.val}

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

/-- **Weak LP Duality for Penalized Layered Flows**: every dual-feasible tuple `(αv, β, γ, μ, z, ζ)`
lower-bounds the penalized layered-flow objective of every primal-feasible `(g, f, eps)`. -/
theorem penalizedFlow_weak_duality {r : α → ℝ} {past : Fin M → Finset α} [NeZero M]
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ} {pen : Fin M × α × ℝ → ℝ}
    {g : Fin M → α × ℝ → ℝ} {f : Fin M → α × ℝ → α × ℝ → ℝ} {eps : Fin M → α → ℝ}
    {αv : Fin M → α → ℝ} {β γ : Fin M × α × ℝ → ℝ} {μ z : ℝ} {ζ : Fin M → α → ℝ}
    (hP : IsNestedRelaxedFlowFeasible r past v normKind eta g f eps)
    (hD : IsPenalizedFlowDualFeasible r past normKind pen αv β γ μ z ζ) :
    penalizedFlowDualObj past v normKind eta αv μ z ζ ≤ nestedPenalizedLPObj r past pen g := by
  classical
  obtain ⟨hg0, hf0, hg_supp, hf_supp, hmarg, hout, hin, hlast, hnorm⟩ :=
    isNestedRelaxedFlowFeasible_iff.mp hP
  have hV_sum :
      (∑ x ∈ nestedRevenueStateVertices r past,
        (αv x.1 x.2.1 - (if x.1.val + 1 < M then β x else 0) -
          (if 0 < x.1.val then γ x else 0) + (if x.1.val = M - 1 then μ else 0)) * g x.1 x.2) ≤
      nestedPenalizedLPObj r past pen g := by
    have h1 :
        (∑ x ∈ nestedRevenueStateVertices r past,
          (αv x.1 x.2.1 - (if x.1.val + 1 < M then β x else 0) -
            (if 0 < x.1.val then γ x else 0) + (if x.1.val = M - 1 then μ else 0)) * g x.1 x.2) ≤
        ∑ x ∈ nestedRevenueStateVertices r past,
          ((if x.1.val = M - 1 then x.2.2 else 0) + pen x) * g x.1 x.2 :=
      Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right (hD.1 x hx) (hg0 x.1 x.2)
    refine h1.trans_eq ?_
    rw [nestedPenalizedLPObj_def, nestedCompactLPObj_def,
      ← Finset.sum_coe_sort (nestedRevenueStateVertices r past)]
    have hsplit : (∑ x : VIdx r past,
          ((if x.1.1.val = M - 1 then x.1.2.2 else 0) + pen x.1) * g x.1.1 x.1.2) =
        (∑ x : VIdx r past, if x.1.1.val = M - 1 then x.1.2.2 * g x.1.1 x.1.2 else 0) +
        ∑ x : VIdx r past, pen x.1 * g x.1.1 x.1.2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [add_mul]; split_ifs <;> ring
    rw [hsplit, sum_VIdx_eq_sum_layer_last r past (fun x ↦ x.2.2 * g x.1 x.2),
      Finset.sum_coe_sort (nestedRevenueStateVertices r past) (fun x ↦ pen x * g x.1 x.2)]
  have hα_term :
      (∑ x ∈ nestedRevenueStateVertices r past, αv x.1 x.2.1 * g x.1 x.2) =
      (∑ p ∈ activePastPairs past, v p.1 p.2 * αv p.1 p.2) +
      ∑ p ∈ activePastPairs past, eps p.1 p.2 * αv p.1 p.2 := by
    rw [← Finset.sum_add_distrib]
    have hV_bi : (∑ x ∈ nestedRevenueStateVertices r past, αv x.1 x.2.1 * g x.1 x.2) =
        ∑ p ∈ activePastPairs past,
          (∑ κ ∈ (past p.1).image r, g p.1 (p.2, κ)) * αv p.1 p.2 := by
      have hV_prod : (∑ x ∈ nestedRevenueStateVertices r past, αv x.1 x.2.1 * g x.1 x.2) =
          ∑ m : Fin M, ∑ i ∈ past m, ∑ κ ∈ (past m).image r, αv m i * g m (i, κ) := by
        rw [nestedRevenueStateVertices_def, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_image]
          · rw [nestedRevenueStateLayer_def, Finset.sum_product]
          · intro u₁ _ u₂ _ hEq
            exact Prod.ext (congrArg (fun t ↦ t.2.1) hEq) (congrArg (fun t ↦ t.2.2) hEq)
        · intro m₁ _ m₂ _ hne
          refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₁
          obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hx₂
          exact hne (congrArg Prod.fst hEq).symm
      rw [hV_prod, activePastPairs_def, Finset.sum_map]
      simp only [Equiv.coe_toEmbedding, Equiv.sigmaEquivProd_apply]
      rw [← Finset.sum_sigma' (f := fun m i ↦ (∑ κ ∈ (past m).image r, g m (i, κ)) * αv m i)]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun κ _ ↦ mul_comm _ _
    rw [hV_bi]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hm := hmarg p.1 p.2 (mem_activePastPairs.mp hp)
    have : (∑ κ ∈ (past p.1).image r, g p.1 (p.2, κ)) = v p.1 p.2 + eps p.1 p.2 := by linarith
    rw [this, add_mul]
  have hβγ_term :
      (∑ x ∈ nestedRevenueStateVertices r past,
        ((if x.1.val + 1 < M then β x else 0) + (if 0 < x.1.val then γ x else 0)) * g x.1 x.2) ≤
      0 := by
    have hE_sum :
        (∑ x ∈ nestedRevenueStateVertices r past,
          ((if x.1.val + 1 < M then β x else 0) + (if 0 < x.1.val then γ x else 0)) * g x.1 x.2) =
        ∑ e ∈ nestedRevenueStateEdges r past, (β e.1 + γ e.2) * f e.1.1 e.1.2 e.2.2 := by
      have hβ_eq :
          (∑ x ∈ nestedRevenueStateVertices r past,
            (if x.1.val + 1 < M then β x else 0) * g x.1 x.2) =
          ∑ e ∈ nestedRevenueStateEdges r past, β e.1 * f e.1.1 e.1.2 e.2.2 := by
        have h1 : (∑ x ∈ nestedRevenueStateVertices r past,
              (if x.1.val + 1 < M then β x else 0) * g x.1 x.2) =
            ∑ xOut : OutIdx r past, β xOut.1 * g xOut.1.1 xOut.1.2 := by
          rw [Finset.sum_coe_sort ((nestedRevenueStateVertices r past).filter fun y ↦ y.1.val +
            1 < M)
            (fun x ↦ β x * g x.1 x.2), Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> simp
        rw [h1]
        have h2 : (∑ xOut : OutIdx r past, β xOut.1 * g xOut.1.1 xOut.1.2) =
            ∑ xOut : OutIdx r past, ∑ e : EIdx r past,
              if e.1.1 = xOut.1 then β e.1.1 * f e.1.1.1 e.1.1.2 e.1.2.2 else 0 := by
          refine Finset.sum_congr rfl fun xOut _ ↦ ?_
          have hout := hout xOut.1.1 (Finset.mem_filter.mp xOut.2).2 xOut.1.2
            (mem_nestedRevenueStateLayer.mpr
              (mem_nestedRevenueStateVertices.mp (Finset.mem_filter.mp xOut.2).1))
          rw [← hout, ← sum_EIdx_out_eq_sum_layer r past xOut f hf_supp, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          split_ifs with h
          · rw [h]
          · simp
        rw [h2, Finset.sum_comm, ← Finset.sum_coe_sort (nestedRevenueStateEdges r past)]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have he' := mem_nestedRevenueStateEdges.mp e.2
        have hm1 : e.1.1.1.val + 1 < M := he'.2.2.1 ▸ e.1.2.1.isLt
        rw [Finset.sum_eq_single ⟨e.1.1, Finset.mem_filter.mpr ⟨he'.1, hm1⟩⟩]
        · simp
        · intro xOut _ hne
          have hne' : e.1.1 ≠ xOut.1 := fun hEq ↦ hne (Subtype.ext hEq.symm)
          simp [hne']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hγ_eq :
          (∑ x ∈ nestedRevenueStateVertices r past,
            (if 0 < x.1.val then γ x else 0) * g x.1 x.2) =
          ∑ e ∈ nestedRevenueStateEdges r past, γ e.2 * f e.1.1 e.1.2 e.2.2 := by
        have h1 : (∑ x ∈ nestedRevenueStateVertices r past,
              (if 0 < x.1.val then γ x else 0) * g x.1 x.2) =
            ∑ xIn : InIdx r past, γ xIn.1 * g xIn.1.1 xIn.1.2 := by
          rw [Finset.sum_coe_sort ((nestedRevenueStateVertices r past).filter fun y ↦ 0 < y.1.val)
            (fun x ↦ γ x * g x.1 x.2), Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> simp
        rw [h1]
        have h2 : (∑ xIn : InIdx r past, γ xIn.1 * g xIn.1.1 xIn.1.2) =
            ∑ xIn : InIdx r past, ∑ e : EIdx r past,
              if e.1.2 = xIn.1 then γ e.1.2 * f e.1.1.1 e.1.1.2 e.1.2.2 else 0 := by
          refine Finset.sum_congr rfl fun xIn _ ↦ ?_
          have hin := hin xIn.1.1 (Finset.mem_filter.mp xIn.2).2 xIn.1.2
            (mem_nestedRevenueStateLayer.mpr
              (mem_nestedRevenueStateVertices.mp (Finset.mem_filter.mp xIn.2).1))
          rw [← hin, ← sum_EIdx_in_eq_sum_layer r past xIn f hf_supp, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          split_ifs with h
          · rw [h]
          · simp
        rw [h2, Finset.sum_comm, ← Finset.sum_coe_sort (nestedRevenueStateEdges r past)]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have he' := mem_nestedRevenueStateEdges.mp e.2
        have hm2 : 0 < e.1.2.1.val := by have := he'.2.2.1; omega
        rw [Finset.sum_eq_single ⟨e.1.2, Finset.mem_filter.mpr ⟨he'.2.1, hm2⟩⟩]
        · simp
        · intro xIn _ hne
          have hne' : e.1.2 ≠ xIn.1 := fun hEq ↦ hne (Subtype.ext hEq.symm)
          simp [hne']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hadd : (∑ x ∈ nestedRevenueStateVertices r past,
            ((if x.1.val + 1 < M then β x else 0) +
              (if 0 < x.1.val then γ x else 0)) * g x.1 x.2) =
          (∑ x ∈ nestedRevenueStateVertices r past,
            (if x.1.val + 1 < M then β x else 0) * g x.1 x.2) +
          (∑ x ∈ nestedRevenueStateVertices r past,
            (if 0 < x.1.val then γ x else 0) * g x.1 x.2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ add_mul _ _ _
      rw [hadd, hβ_eq, hγ_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ (add_mul _ _ _).symm
    rw [hE_sum]
    exact Finset.sum_nonpos fun e he ↦
      mul_nonpos_of_nonpos_of_nonneg (hD.2.1 e he) (hf0 e.1.1 e.1.2 e.2.2)
  have hμ_term :
      (∑ x ∈ nestedRevenueStateVertices r past,
        (if x.1.val = M - 1 then μ else 0) * g x.1 x.2) = μ := by
    rw [← Finset.sum_coe_sort (nestedRevenueStateVertices r past)]
    have h1 : (∑ x : VIdx r past,
          (if x.1.1.val = M - 1 then μ else 0) * g x.1.1 x.1.2) =
        ∑ x : VIdx r past, if x.1.1.val = M - 1 then μ * g x.1.1 x.1.2 else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [h1, sum_VIdx_eq_sum_layer_last r past (fun x ↦ μ * g x.1 x.2),
      ← Finset.mul_sum, hlast, mul_one]
  have hnorm_term :
      -(match normKind with
        | .l1 => eta * z
        | .lInf => eta * ∑ p ∈ activePastPairs past, ζ p.1 p.2) ≤
      ∑ p ∈ activePastPairs past, eps p.1 p.2 * αv p.1 p.2 := by
    cases normKind with
    | l1 =>
      have h1 : -(∑ p ∈ activePastPairs past, |eps p.1 p.2| * z) ≤
          ∑ p ∈ activePastPairs past, eps p.1 p.2 * αv p.1 p.2 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hα := hD.2.2.2 p.1 p.2 (mem_activePastPairs.mp hp)
        have habs : |αv p.1 p.2| ≤ z := abs_le.mpr hα
        have hmul : -( |eps p.1 p.2| * |αv p.1 p.2| ) ≤ eps p.1 p.2 * αv p.1 p.2 := by
          rw [← abs_mul]; exact neg_abs_le _
        have hmul2 : |eps p.1 p.2| * |αv p.1 p.2| ≤ |eps p.1 p.2| * z :=
          mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        linarith
      have h2 : (∑ p ∈ activePastPairs past, |eps p.1 p.2| * z) ≤ eta * z := by
        rw [← Finset.sum_mul]
        have hnorm_b := hnorm
        rw [assortmentErrNorm_l1] at hnorm_b
        exact mul_le_mul_of_nonneg_right hnorm_b hD.2.2.1
      linarith
    | lInf =>
      have h1 : -(∑ p ∈ activePastPairs past, |eps p.1 p.2| * ζ p.1 p.2) ≤
          ∑ p ∈ activePastPairs past, eps p.1 p.2 * αv p.1 p.2 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hα := hD.2.2 p.1 p.2 (mem_activePastPairs.mp hp)
        have habs : |αv p.1 p.2| ≤ ζ p.1 p.2 := abs_le.mpr hα.2
        have hmul : -( |eps p.1 p.2| * |αv p.1 p.2| ) ≤ eps p.1 p.2 * αv p.1 p.2 := by
          rw [← abs_mul]; exact neg_abs_le _
        have hmul2 : |eps p.1 p.2| * |αv p.1 p.2| ≤ |eps p.1 p.2| * ζ p.1 p.2 :=
          mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        linarith
      have h2 : (∑ p ∈ activePastPairs past, |eps p.1 p.2| * ζ p.1 p.2) ≤
          eta * ∑ p ∈ activePastPairs past, ζ p.1 p.2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hnorm_b := hnorm
        rw [assortmentErrNorm_lInf, dite_eq_left ⟨p, hp⟩] at hnorm_b
        have hle : |eps p.1 p.2| ≤ eta :=
          (Finset.le_sup' (fun q : Fin M × α ↦ |eps q.1 q.2|) hp).trans hnorm_b
        exact mul_le_mul_of_nonneg_right hle (hD.2.2 p.1 p.2 (mem_activePastPairs.mp hp)).1
      linarith
  have hdecomp :
      (∑ x ∈ nestedRevenueStateVertices r past,
        (αv x.1 x.2.1 - (if x.1.val + 1 < M then β x else 0) -
          (if 0 < x.1.val then γ x else 0) + (if x.1.val = M - 1 then μ else 0)) * g x.1 x.2) =
      (∑ x ∈ nestedRevenueStateVertices r past, αv x.1 x.2.1 * g x.1 x.2) -
      (∑ x ∈ nestedRevenueStateVertices r past,
        ((if x.1.val + 1 < M then β x else 0) + (if 0 < x.1.val then γ x else 0)) * g x.1 x.2) +
      (∑ x ∈ nestedRevenueStateVertices r past,
        (if x.1.val = M - 1 then μ else 0) * g x.1 x.2) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [penalizedFlowDualObj_def]
  cases normKind <;> dsimp only at hnorm_term ⊢ <;> linarith

/-- **Strong LP Duality (Simultaneous Primal-Dual Attainment)** for the penalized layered-flow LP
under arbitrary error norm `normKind` and tolerance `0 ≤ eta`. -/
theorem exists_penalizedFlowDual_eq_primal {r : α → ℝ} {past : Fin M → Finset α} [NeZero M]
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ} {pen : Fin M × α × ℝ → ℝ}
    (heta : 0 ≤ eta)
    (hfeas : ∃ g f eps, IsNestedRelaxedFlowFeasible r past v normKind eta g f eps) :
    ∃ (g : Fin M → α × ℝ → ℝ) (f : Fin M → α × ℝ → α × ℝ → ℝ) (eps : Fin M → α → ℝ)
      (αv : Fin M → α → ℝ) (β γ : Fin M × α × ℝ → ℝ) (μ z : ℝ) (ζ : Fin M → α → ℝ),
      IsNestedRelaxedFlowFeasible r past v normKind eta g f eps ∧
      IsPenalizedFlowDualFeasible r past normKind pen αv β γ μ z ζ ∧
      (∀ g' f' eps', IsNestedRelaxedFlowFeasible r past v normKind eta g' f' eps' →
        nestedPenalizedLPObj r past pen g ≤ nestedPenalizedLPObj r past pen g') ∧
      (∀ αv' β' γ' μ' z' ζ',
        IsPenalizedFlowDualFeasible r past normKind pen αv' β' γ' μ' z' ζ' →
          penalizedFlowDualObj past v normKind eta αv' μ' z' ζ' ≤
            penalizedFlowDualObj past v normKind eta αv μ z ζ) ∧
      nestedPenalizedLPObj r past pen g =
        penalizedFlowDualObj past v normKind eta αv μ z ζ := by
  cases normKind with
  | l1 => exact exists_penalizedFlowDual_eq_primal_l1 hfeas
  | lInf => exact exists_penalizedFlowDual_eq_primal_lInf heta hfeas

/-- **Strong LP Duality (`sInf = sSup`)** for the penalized layered-flow LP under arbitrary error
norm `normKind` and tolerance `0 ≤ eta`. -/
theorem sInf_nestedPenalizedLP_eq_sSup_dual {r : α → ℝ} {past : Fin M → Finset α} [NeZero M]
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta : ℝ} {pen : Fin M × α × ℝ → ℝ}
    (heta : 0 ≤ eta)
    (hfeas : ∃ g f eps, IsNestedRelaxedFlowFeasible r past v normKind eta g f eps) :
    sInf {val : ℝ | ∃ g f eps,
        IsNestedRelaxedFlowFeasible r past v normKind eta g f eps ∧
          val = nestedPenalizedLPObj r past pen g} =
      sSup {val : ℝ | ∃ αv β γ μ z ζ,
        IsPenalizedFlowDualFeasible r past normKind pen αv β γ μ z ζ ∧
          val = penalizedFlowDualObj past v normKind eta αv μ z ζ} := by
  obtain ⟨g, f, eps, αv, β, γ, μ, z, ζ, hg, hd, hPopt, hDopt, hEq⟩ :=
    exists_penalizedFlowDual_eq_primal heta hfeas
  have hInf : IsLeast {val : ℝ | ∃ g' f' eps',
        IsNestedRelaxedFlowFeasible r past v normKind eta g' f' eps' ∧
          val = nestedPenalizedLPObj r past pen g'}
      (nestedPenalizedLPObj r past pen g) :=
    ⟨⟨g, f, eps, hg, rfl⟩, by
      rintro _ ⟨g', f', eps', hf', rfl⟩
      exact hPopt g' f' eps' hf'⟩
  have hSup : IsGreatest {val : ℝ | ∃ αv' β' γ' μ' z' ζ',
        IsPenalizedFlowDualFeasible r past normKind pen αv' β' γ' μ' z' ζ' ∧
          val = penalizedFlowDualObj past v normKind eta αv' μ' z' ζ'}
      (penalizedFlowDualObj past v normKind eta αv μ z ζ) :=
    ⟨⟨αv, β, γ, μ, z, ζ, hd, rfl⟩, by
      rintro _ ⟨αv', β', γ', μ', z', ζ', hd', rfl⟩
      exact hDopt αv' β' γ' μ' z' ζ' hd'⟩
  rw [hInf.csInf_eq, hSup.csSup_eq, hEq]

/-- Primal feasibility at `η = 0` forces the observed terminal-stage choice probabilities to sum
to `1`. -/
theorem sum_last_eq_one_of_isNestedRelaxedFlowFeasible_zero {r : α → ℝ}
    {past : Fin M → Finset α} [NeZero M] {v : Fin M → α → ℝ} {normKind : ErrNormKind}
    {g : Fin M → α × ℝ → ℝ} {f : Fin M → α × ℝ → α × ℝ → ℝ} {eps : Fin M → α → ℝ}
    (hfeas : IsNestedRelaxedFlowFeasible r past v normKind 0 g f eps) :
    ∑ i ∈ past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩,
      v ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ i = 1 := by
  let mLast : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩
  obtain ⟨_, _, _, _, hmarg, _, _, hlast, hnorm⟩ := isNestedRelaxedFlowFeasible_iff.mp hfeas
  have heps0 : ∀ m : Fin M, ∀ i ∈ past m, eps m i = 0 :=
    (assortmentErrNorm_le_zero_iff normKind past eps).mp hnorm
  have hsum : (∑ i ∈ past mLast, v mLast i) =
      ∑ i ∈ past mLast, ∑ κ ∈ (past mLast).image r, g mLast (i, κ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h := hmarg mLast i hi
    rw [heps0 mLast i hi, sub_zero] at h
    exact h.symm
  rw [hsum, ← Finset.sum_product']
  simpa [nestedRevenueStateLayer_def] using hlast

/-- **Weak LP Duality for the Simplified Zero-Tolerance Dual**: every `DualZero`-feasible
`(αv, β, γ)` lower-bounds the primal objective at `η = 0`. -/
theorem penalizedFlowZero_weak_duality {r : α → ℝ} {past : Fin M → Finset α} [NeZero M]
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {pen : Fin M × α × ℝ → ℝ}
    {g : Fin M → α × ℝ → ℝ} {f : Fin M → α × ℝ → α × ℝ → ℝ} {eps : Fin M → α → ℝ}
    {αv : Fin M → α → ℝ} {β γ : Fin M × α × ℝ → ℝ}
    (hP : IsNestedRelaxedFlowFeasible r past v normKind 0 g f eps)
    (hD : IsPenalizedFlowDualZeroFeasible r past pen αv β γ) :
    penalizedFlowDualZeroObj past v αv ≤ nestedPenalizedLPObj r past pen g := by
  let z : ℝ := ∑ p ∈ activePastPairs past, |αv p.1 p.2|
  let ζ : Fin M → α → ℝ := fun m i ↦ |αv m i|
  have hD' : IsPenalizedFlowDualFeasible r past normKind pen αv β γ 0 z ζ := by
    refine ⟨fun x hx ↦ ?_, hD.2, ?_⟩
    · have := hD.1 x hx
      split_ifs at this ⊢ <;> linarith
    · cases normKind with
      | l1 =>
        refine ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun m i hi ↦ ?_⟩
        have hle : |αv m i| ≤ z := by
          dsimp [z]
          exact Finset.single_le_sum (fun q _ ↦ abs_nonneg (αv q.1 q.2))
            (show (m, i) ∈ activePastPairs past from mem_activePastPairs.mpr hi)
        exact abs_le.mp hle
      | lInf =>
        intro m i _
        exact ⟨abs_nonneg _, neg_abs_le _, le_abs_self _⟩
  have hweak := penalizedFlow_weak_duality hP hD'
  cases normKind with
  | l1 => simpa [penalizedFlowDualObj_l1, penalizedFlowDualZeroObj_def] using hweak
  | lInf => simpa [penalizedFlowDualObj_lInf, penalizedFlowDualZeroObj_def] using hweak

/-- **Strong LP Duality (Attainment) for the Simplified Zero-Tolerance (`η = 0`) Dual**. -/
theorem exists_penalizedFlowDualZero_eq_primal {r : α → ℝ} {past : Fin M → Finset α} [NeZero M]
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {pen : Fin M × α × ℝ → ℝ}
    (hfeas : ∃ g f eps, IsNestedRelaxedFlowFeasible r past v normKind 0 g f eps) :
    ∃ (g : Fin M → α × ℝ → ℝ) (f : Fin M → α × ℝ → α × ℝ → ℝ) (eps : Fin M → α → ℝ)
      (αv : Fin M → α → ℝ) (β γ : Fin M × α × ℝ → ℝ),
      IsNestedRelaxedFlowFeasible r past v normKind 0 g f eps ∧
      IsPenalizedFlowDualZeroFeasible r past pen αv β γ ∧
      (∀ g' f' eps', IsNestedRelaxedFlowFeasible r past v normKind 0 g' f' eps' →
        nestedPenalizedLPObj r past pen g ≤ nestedPenalizedLPObj r past pen g') ∧
      (∀ αv' β' γ', IsPenalizedFlowDualZeroFeasible r past pen αv' β' γ' →
        penalizedFlowDualZeroObj past v αv' ≤ penalizedFlowDualZeroObj past v αv) ∧
      nestedPenalizedLPObj r past pen g = penalizedFlowDualZeroObj past v αv := by
  obtain ⟨g, f, eps, αv, β, γ, μ, z, ζ, hg, hd, hPopt, _, hEq⟩ :=
    exists_penalizedFlowDual_eq_primal (pen := pen) le_rfl hfeas
  have hv_last : ∑ i ∈ past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩,
      v ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ i = 1 :=
    sum_last_eq_one_of_isNestedRelaxedFlowFeasible_zero hg
  let αv' : Fin M → α → ℝ := fun m i ↦ αv m i + if m.val = M - 1 then μ else 0
  have hd' : IsPenalizedFlowDualZeroFeasible r past pen αv' β γ := by
    refine ⟨fun x hx ↦ ?_, hd.2.1⟩
    have hx' := hd.1 x hx
    dsimp [αv']
    linarith
  have hobj' : penalizedFlowDualZeroObj past v αv' =
      penalizedFlowDualObj past v normKind 0 αv μ z ζ := by
    have hshift :
        (∑ p ∈ activePastPairs past, v p.1 p.2 * (if p.1.val = M - 1 then μ else 0)) = μ := by
      rw [activePastPairs_def, Finset.sum_map]
      simp only [Equiv.coe_toEmbedding, Equiv.sigmaEquivProd_apply]
      rw [← Finset.sum_sigma' (f := fun m i ↦ v m i * (if m.val = M - 1 then μ else 0))]
      let mLast : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩
      rw [Finset.sum_eq_single mLast]
      · simp only [mLast, ↓reduceIte, ← Finset.sum_mul, hv_last, one_mul]
      · intro m _ hne
        have hne' : m.val ≠ M - 1 := fun h ↦ hne (Fin.ext h)
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hsum : penalizedFlowDualZeroObj past v αv' =
        (∑ p ∈ activePastPairs past, v p.1 p.2 * αv p.1 p.2) + μ := by
      rw [penalizedFlowDualZeroObj_def, ← hshift, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by dsimp [αv']; ring
    rw [hsum]
    cases normKind with
    | l1 => simp [penalizedFlowDualObj_l1]
    | lInf => simp [penalizedFlowDualObj_lInf]
  have hEq' : nestedPenalizedLPObj r past pen g = penalizedFlowDualZeroObj past v αv' := by
    rw [hEq, hobj']
  refine ⟨g, f, eps, αv', β, γ, hg, hd', hPopt, fun αv₂ β₂ γ₂ hd₂ ↦ ?_, hEq'⟩
  rw [← hEq']
  exact penalizedFlowZero_weak_duality hg hd₂

/-- **Strong LP Duality (`sInf = sSup`) for the Simplified Zero-Tolerance (`η = 0`) Dual**. -/
theorem sInf_nestedPenalizedLP_zero_eq_sSup_dualZero {r : α → ℝ}
    {past : Fin M → Finset α} [NeZero M] {v : Fin M → α → ℝ} {normKind : ErrNormKind}
    {pen : Fin M × α × ℝ → ℝ}
    (hfeas : ∃ g f eps, IsNestedRelaxedFlowFeasible r past v normKind 0 g f eps) :
    sInf {val : ℝ | ∃ g f eps,
        IsNestedRelaxedFlowFeasible r past v normKind 0 g f eps ∧
          val = nestedPenalizedLPObj r past pen g} =
      sSup {val : ℝ | ∃ αv β γ,
        IsPenalizedFlowDualZeroFeasible r past pen αv β γ ∧
          val = penalizedFlowDualZeroObj past v αv} := by
  obtain ⟨g, f, eps, αv, β, γ, hg, hd, hPopt, hDopt, hEq⟩ :=
    exists_penalizedFlowDualZero_eq_primal hfeas
  have hInf : IsLeast {val : ℝ | ∃ g' f' eps',
        IsNestedRelaxedFlowFeasible r past v normKind 0 g' f' eps' ∧
          val = nestedPenalizedLPObj r past pen g'}
      (nestedPenalizedLPObj r past pen g) :=
    ⟨⟨g, f, eps, hg, rfl⟩, by
      rintro _ ⟨g', f', eps', hf', rfl⟩
      exact hPopt g' f' eps' hf'⟩
  have hSup : IsGreatest {val : ℝ | ∃ αv' β' γ',
        IsPenalizedFlowDualZeroFeasible r past pen αv' β' γ' ∧
          val = penalizedFlowDualZeroObj past v αv'}
      (penalizedFlowDualZeroObj past v αv) :=
    ⟨⟨αv, β, γ, hd, rfl⟩, by
      rintro _ ⟨αv', β', γ', hd', rfl⟩
      exact hDopt αv' β' γ' hd'⟩
  rw [hInf.csInf_eq, hSup.csSup_eq, hEq]

end PenalizedFlowDuality

/-! ### Positive and Negative `Fin 2` Witness -/

section Witnesses

/-- Positive and negative `Fin 2` strong-duality witness for `IsNestedRelaxedFlowFeasible` and
`IsPenalizedFlowDualZeroFeasible`: explicit primal and dual optimal solutions attain common value
`1`, certifying exact `sInf = sSup = 1`, while an infeasible dual multiplier fails
`IsPenalizedFlowDualZeroFeasible`. -/
theorem penalizedFlowDuality_fin2_witness :
    let r : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    let past : Fin 2 → Finset (Fin 2) := fun m ↦ if m = 0 then {0} else {0, 1}
    let v : Fin 2 → Fin 2 → ℝ := fun m i ↦ if m = 0 then (if i = 0 then 1 else 0) else 1 / 2
    let pen : Fin 2 × Fin 2 × ℝ → ℝ := fun _ ↦ 0
    (∃ g f eps, IsNestedRelaxedFlowFeasible r past v .l1 0 g f eps ∧
      nestedPenalizedLPObj r past pen g = 1) ∧
    (∃ αv β γ, IsPenalizedFlowDualZeroFeasible r past pen αv β γ ∧
      penalizedFlowDualZeroObj past v αv = 1) ∧
    (∃ αv β γ, ¬ IsPenalizedFlowDualZeroFeasible r past pen αv β γ) ∧
    sInf {val : ℝ | ∃ g f eps,
        IsNestedRelaxedFlowFeasible r past v .l1 0 g f eps ∧
          val = nestedPenalizedLPObj r past pen g} =
      sSup {val : ℝ | ∃ αv β γ,
        IsPenalizedFlowDualZeroFeasible r past pen αv β γ ∧
          val = penalizedFlowDualZeroObj past v αv} := by
  classical
  intro r past v pen
  have hB1 : freshAssortmentBlock past 1 = {1} := by
    ext i
    rw [mem_freshAssortmentBlock]
    fin_cases i
    · constructor
      · intro h; exact absurd (by simp [past] : (0 : Fin 2) ∈ past 0) (h.2 0 (by decide))
      · intro h; simp at h
    · constructor
      · intro _; simp
      · intro _
        refine ⟨by simp [past], fun m' hm' ↦ ?_⟩
        have hm0 : m' = 0 := Fin.ext (Nat.lt_one_iff.mp (Fin.mk_lt_mk.mp hm'))
        subst hm0; simp [past]
  have hL0 : nestedRevenueStateLayer r past 0 = {(0, (1 : ℝ))} := by
    ext ⟨i, κ⟩
    rw [mem_nestedRevenueStateLayer]
    fin_cases i <;> simp [past, r, eq_comm]
  have hL1 : nestedRevenueStateLayer r past 1 =
      {(0, (1 : ℝ)), (0, (2 : ℝ)), (1, (1 : ℝ)), (1, (2 : ℝ))} := by
    ext ⟨i, κ⟩
    rw [mem_nestedRevenueStateLayer]
    fin_cases i <;> simp [past, r, eq_comm]
  let g : Fin 2 → Fin 2 × ℝ → ℝ := fun m u ↦
    if m = 0 ∧ u = (0, 1) then 1
    else if m = 1 ∧ (u = (0, 1) ∨ u = (1, 1)) then 1 / 2
    else 0
  let f : Fin 2 → Fin 2 × ℝ → Fin 2 × ℝ → ℝ := fun m u w ↦
    if m = 0 ∧ u = (0, 1) ∧ (w = (0, 1) ∨ w = (1, 1)) then 1 / 2 else 0
  have hP : IsNestedRelaxedFlowFeasible r past v .l1 0 g f 0 := by
    rw [isNestedRelaxedFlowFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m u; dsimp [g]; split_ifs <;> norm_num
    · intro m u w; dsimp [f]; split_ifs <;> norm_num
    · intro m u hnot
      have hnotL : u ∉ nestedRevenueStateLayer r past m := fun hL ↦
        hnot (mem_nestedRevenueStateVertices.mpr (mem_nestedRevenueStateLayer.mp hL))
      have hm_cases : m = 0 ∨ m = 1 := by fin_cases m <;> simp
      rcases hm_cases with rfl | rfl
      · rw [hL0] at hnotL
        have hne : u ≠ (0, 1) := by simpa using hnotL
        simp [g, hne]
      · rw [hL1] at hnotL
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotL
        simp [g, hnotL.1, hnotL.2.2.1]
    · intro m hm u w hnot
      have hm_cases : m = 0 ∨ m = 1 := by fin_cases m <;> simp
      rcases hm_cases with rfl | rfl
      · have hE01 : ((0, (0, (1 : ℝ))), (1, (0, (1 : ℝ)))) ∈ nestedRevenueStateEdges r past := by
          rw [mem_nestedRevenueStateEdges]
          refine ⟨mem_nestedRevenueStateVertices.mpr (mem_nestedRevenueStateLayer.mp
            (by rw [hL0]; simp)),
            mem_nestedRevenueStateVertices.mpr (mem_nestedRevenueStateLayer.mp
            (by rw [hL1]; simp)), rfl, by simp, by simp⟩
        have hE11 : ((0, (0, (1 : ℝ))), (1, (1, (1 : ℝ)))) ∈ nestedRevenueStateEdges r past := by
          rw [mem_nestedRevenueStateEdges]
          refine ⟨mem_nestedRevenueStateVertices.mpr (mem_nestedRevenueStateLayer.mp
            (by rw [hL0]; simp)),
            mem_nestedRevenueStateVertices.mpr (mem_nestedRevenueStateLayer.mp
            (by rw [hL1]; simp)), rfl, by simp [hB1], by simp⟩
        dsimp [f]
        split_ifs with h
        · rcases h.2.2 with rfl | rfl
          · exact absurd hE01 (by simpa [h.2.1] using hnot)
          · exact absurd hE11 (by simpa [h.2.1] using hnot)
        · rfl
      · omega
    · intro m i hi
      fin_cases m <;> fin_cases i <;> dsimp
      · have him : (past 0).image r = {1} := by ext κ; simp [past, r]
        rw [him]; norm_num [g, v]
      · simp [past] at hi
      · have him : (past 1).image r = {1, 2} := by
          ext κ; simp [past, r, eq_comm]
        rw [him, Finset.sum_pair (by norm_num)]; norm_num [g, v]
      · have him : (past 1).image r = {1, 2} := by
          ext κ; simp [past, r, eq_comm]
        rw [him, Finset.sum_pair (by norm_num)]; norm_num [g, v]
    · intro m hm u hu
      have hm_cases : m = 0 ∨ m = 1 := by fin_cases m <;> simp
      rcases hm_cases with rfl | rfl
      · rw [hL0, Finset.mem_singleton] at hu
        subst hu
        have hm1 : (⟨(0 : Fin 2).val + 1, hm⟩ : Fin 2) = 1 := rfl
        simp only [hm1, hL1]
        have hsum : ∑ w ∈ ({(0, (1 : ℝ)), (0, (2 : ℝ)), (1, (1 : ℝ)), (1, (2 : ℝ))} :
            Finset (Fin 2 × ℝ)), f 0 (0, 1) w = 1 := by
          rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
            Finset.sum_insert (by norm_num), Finset.sum_singleton]
          norm_num [f]
        simpa [g] using hsum
      · omega
    · intro m hm w hw
      have hm_cases : m = 0 ∨ m = 1 := by fin_cases m <;> simp
      rcases hm_cases with rfl | rfl
      · omega
      · have hm0 : (⟨(1 : Fin 2).val - 1, by omega⟩ : Fin 2) = 0 := rfl
        simp only [hm0, hL0, Finset.sum_singleton]
        rw [hL1] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> norm_num [f, g]
    · have h1 : (⟨2 - 1, Nat.sub_lt (NeZero.pos 2) zero_lt_one⟩ : Fin 2) = 1 := rfl
      rw [h1, hL1, Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
        Finset.sum_insert (by norm_num), Finset.sum_singleton]
      norm_num [g]
    · simp
  have hP_obj : nestedPenalizedLPObj r past pen g = 1 := by
    rw [nestedPenalizedLPObj_def, nestedCompactLPObj_def]
    have h1 : (⟨2 - 1, Nat.sub_lt (NeZero.pos 2) zero_lt_one⟩ : Fin 2) = 1 := rfl
    rw [h1, hL1, Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
      Finset.sum_insert (by norm_num), Finset.sum_singleton]
    norm_num [g, pen]
  let αv : Fin 2 → Fin 2 → ℝ := fun m _ ↦ if m = 0 then 0 else 1
  have hD : IsPenalizedFlowDualZeroFeasible r past pen αv 0 0 := by
    refine ⟨fun x hx ↦ ?_, fun _ _ ↦ by norm_num⟩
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
  have hD_obj : penalizedFlowDualZeroObj past v αv = 1 := by
    rw [penalizedFlowDualZeroObj_def, activePastPairs_def, Finset.sum_map]
    simp only [Equiv.coe_toEmbedding, Equiv.sigmaEquivProd_apply]
    rw [← Finset.sum_sigma' (f := fun m i ↦ v m i * αv m i), Fin.sum_univ_two]
    have h0 : ∑ i ∈ past 0, v 0 i * αv 0 i = 0 := by
      have : past 0 = {0} := rfl
      rw [this, Finset.sum_singleton]; norm_num [v, αv]
    have h1 : ∑ i ∈ past 1, v 1 i * αv 1 i = 1 := by
      have : past 1 = {0, 1} := rfl
      rw [this, Finset.sum_pair (by decide)]; norm_num [v, αv]
    linarith
  have hD_neg : ¬ IsPenalizedFlowDualZeroFeasible r past pen (fun _ _ ↦ 2) 0 0 := by
    intro h
    have hv0 : ((0 : Fin 2), (0 : Fin 2), (1 : ℝ)) ∈ nestedRevenueStateVertices r past :=
      mem_nestedRevenueStateVertices.mpr (mem_nestedRevenueStateLayer.mp (by rw [hL0]; simp))
    have hle := h.1 _ hv0
    norm_num [pen] at hle
  exact ⟨⟨g, f, 0, hP, hP_obj⟩, ⟨αv, 0, 0, hD, hD_obj⟩, ⟨fun _ _ ↦ 2, 0, 0, hD_neg⟩,
    sInf_nestedPenalizedLP_zero_eq_sSup_dualZero ⟨g, f, 0, hP⟩⟩

end Witnesses

end Optimization
