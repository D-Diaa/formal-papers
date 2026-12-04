/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Robust.NestedParetoMILP

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial-Size Matrix MILP Formulation for Pareto Experimentation

This module constructs an explicit finite-dimensional `Optimization.MixedBinaryLinearForm`
for the Pareto experimentation problem `(RO-Pareto)` under nested past assortments, proving that
it uses `n` binary variables, `≤ M * (n + 1)^4 + 3 * M * (n + 1)^2 + 4 * M * (n + 1) + 2`
continuous variables, and
`≤ 2 * M * (n + 1)^4 + M * (n + 1)^3 + 8 * M * (n + 1)^2 + 10 * M * (n + 1) + 2 * n + 5`
linear inequality constraints `A *ᵥ w ≤ b`.

## Main declarations

* `Optimization.exists_mixedBinaryLinearForm_paretoBestCaseValue`: explicit polynomial-size
  matrix MILP reformulation for `(RO-Pareto)`.
* `Optimization.nestedParetoMatrix_fin2_witness`: non-degenerate `Fin 2` witness certifying the
  explicit matrix MILP bounds, feasibility, attainment, and `sSup` identity.

## Verification

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators Matrix

namespace Optimization

open ProbabilityTheory

section PolySizeParetoMILP

private abbrev PIdx {α : Type*} {M : ℕ} (past : Fin M → Finset α) :=
  {p : Fin M × α // p ∈ activePastPairs past}

private abbrev VIdx {α : Type*} [DecidableEq α] {M : ℕ} (r : α → ℝ)
    (past : Fin M → Finset α) :=
  {x : Fin M × α × ℝ // x ∈ nestedRevenueStateVertices r past}

private abbrev EIdx {α : Type*} [DecidableEq α] {M : ℕ} (r : α → ℝ)
    (past : Fin M → Finset α) :=
  {e : (Fin M × α × ℝ) × (Fin M × α × ℝ) // e ∈ nestedRevenueStateEdges r past}

private abbrev ParetoContIdx {α : Type*} [DecidableEq α] {M : ℕ} (r : α → ℝ)
    (past : Fin M → Finset α) :=
  (VIdx r past ⊕ EIdx r past ⊕ PIdx past ⊕ PIdx past) ⊕
    (PIdx past ⊕ VIdx r past ⊕ VIdx r past ⊕ (Unit ⊕ Unit) ⊕ PIdx past)

private abbrev ParetoRowIdx {α : Type*} [DecidableEq α] {M : ℕ} (r : α → ℝ)
    (past : Fin M → Finset α) (i0 : α) :=
  ({i : α // i ≠ i0} ⊕ {i : α // i ≠ i0}) ⊕
    ((VIdx r past ⊕ EIdx r past ⊕ PIdx past ⊕ PIdx past) ⊕
      (PIdx past ⊕ PIdx past ⊕ VIdx r past ⊕ VIdx r past ⊕ VIdx r past ⊕ VIdx r past ⊕
        (Unit ⊕ Unit) ⊕ (Unit ⊕ PIdx past)) ⊕
      (VIdx r past ⊕ VIdx r past ⊕ (VIdx r past × α))) ⊕
    (VIdx r past ⊕ EIdx r past ⊕
      Unit ⊕ PIdx past ⊕ PIdx past ⊕ PIdx past ⊕ PIdx past ⊕ PIdx past ⊕ Unit)

private theorem card_activePastPairs_le' {α : Type*} [Fintype α] {M : ℕ}
    (past : Fin M → Finset α) :
    (activePastPairs past).card ≤ M * Fintype.card α := by
  classical
  rw [activePastPairs_def, Finset.card_map, Finset.card_sigma]
  calc
    ∑ m : Fin M, (past m).card ≤ ∑ _m : Fin M, Fintype.card α :=
      Finset.sum_le_sum fun m _ ↦ Finset.card_le_univ (past m)
    _ = M * Fintype.card α := by simp

private noncomputable def penaltyCoeffP {α : Type*} [DecidableEq α] {M : ℕ}
    (r : α → ℝ) (past : Fin M → Finset α) (rMax : ℝ) (v : Fin M × α × ℝ) (a : α) : ℝ :=
  (if a = v.2.1 ∧ v.2.1 ∈ freshAssortmentBlock past v.1 ∧ v.2.2 ≠ r v.2.1 then rMax else 0) +
  (if a = v.2.1 ∧ v.2.1 ∉ freshAssortmentBlock past v.1 ∧
      v.2.2 ∈ (freshAssortmentBlock past v.1).image r then rMax else 0) -
  (if a ∈ freshAssortmentBlock past v.1 ∧ r a = v.2.2 then rMax else 0)

private theorem nestedBigMPenalty_eq_const_add_sumP {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℕ} (r : α → ℝ) (past : Fin M → Finset α) (rMax : ℝ) (i0 : α) {x : α → ℝ}
    (hx0 : x i0 = 1) (v : Fin M × α × ℝ) :
    nestedBigMPenalty r past rMax x v =
      (penaltyCoeffP r past rMax v i0 +
          ∑ j ∈ freshAssortmentBlock past v.1, if r j = v.2.2 then rMax else 0) +
        ∑ j : {i : α // i ≠ i0}, penaltyCoeffP r past rMax v j.1 * x j.1 := by
  classical
  have hsum_all : (∑ a : α, penaltyCoeffP r past rMax v a * x a) +
      (∑ j ∈ freshAssortmentBlock past v.1, if r j = v.2.2 then rMax else 0) =
      nestedBigMPenalty r past rMax x v := by
    have hsplit : ∀ a : α, penaltyCoeffP r past rMax v a * x a =
        (if a = v.2.1 ∧ v.2.1 ∈ freshAssortmentBlock past v.1 ∧ v.2.2 ≠ r v.2.1
          then rMax * x a else 0) +
        (if a = v.2.1 ∧ v.2.1 ∉ freshAssortmentBlock past v.1 ∧
            v.2.2 ∈ (freshAssortmentBlock past v.1).image r then rMax * x a else 0) -
        (if a ∈ freshAssortmentBlock past v.1 ∧ r a = v.2.2 then rMax * x a else 0) := by
      intro a; dsimp [penaltyCoeffP]; split_ifs <;> ring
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
  have hsplit_i0 : (∑ a : α, penaltyCoeffP r past rMax v a * x a) =
      penaltyCoeffP r past rMax v i0 +
        ∑ j : {i : α // i ≠ i0}, penaltyCoeffP r past rMax v j.1 * x j.1 := by
    rw [← Finset.add_sum_erase Finset.univ (fun a ↦ penaltyCoeffP r past rMax v a * x a)
      (Finset.mem_univ i0), hx0, mul_one]
    congr 1
    rw [← Finset.sum_coe_sort (Finset.univ.erase i0)]
    refine Finset.sum_bij (fun a _ ↦ ⟨a.1, (Finset.mem_erase.mp a.2).1⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {i : α // i ≠ i0} → α) h))
      (fun b _ ↦ ⟨⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  linarith

private theorem sum_VIdx_eq_layer_last_P {α : Type*} [DecidableEq α] {M : ℕ} [NeZero M]
    (r : α → ℝ) (past : Fin M → Finset α) (φ : Fin M × α × ℝ → ℝ) :
    (∑ x : VIdx r past, if x.1.1.val = M - 1 then φ x.1 else 0) =
      ∑ u ∈ nestedRevenueStateLayer r past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩,
        φ (⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩, u) := by
  classical
  let mLast : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩
  rw [Finset.sum_coe_sort (nestedRevenueStateVertices r past)
    (fun x ↦ if x.1.val = M - 1 then φ x else 0), ← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ ↦ x.2)
    (fun x hx ↦ mem_nestedRevenueStateLayer.mpr (mem_nestedRevenueStateVertices.mp
      ((Prod.ext (Fin.ext (Finset.mem_filter.mp hx).2) rfl : x = (mLast, x.2)) ▸
        (Finset.mem_filter.mp hx).1)))
    (fun _ hx₁ _ hx₂ hEq ↦ Prod.ext (Fin.ext ((Finset.mem_filter.mp hx₁).2.trans
      (Finset.mem_filter.mp hx₂).2.symm)) hEq)
    (fun u hu ↦ ⟨(mLast, u), Finset.mem_filter.mpr
      ⟨mem_nestedRevenueStateVertices.mpr (mem_nestedRevenueStateLayer.mp hu), rfl⟩, rfl⟩)
    (fun x hx ↦ congrArg φ (Prod.ext (Fin.ext (Finset.mem_filter.mp hx).2) rfl))

private theorem sum_VIdx_eq_image_r_P {α : Type*} [DecidableEq α] {M : ℕ} (r : α → ℝ)
    (past : Fin M → Finset α) (p : PIdx past) (φ : Fin M × α × ℝ → ℝ) :
    (∑ x : VIdx r past, if x.1.1 = p.1.1 ∧ x.1.2.1 = p.1.2 then φ x.1 else 0) =
      ∑ κ ∈ (past p.1.1).image r, φ (p.1.1, p.1.2, κ) := by
  classical
  rw [Finset.sum_coe_sort (nestedRevenueStateVertices r past)
    (fun x ↦ if x.1 = p.1.1 ∧ x.2.1 = p.1.2 then φ x else 0), ← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ ↦ x.2.2) ?_ ?_
    (fun κ hκ ↦ let ⟨j, hj, hrj⟩ := Finset.mem_image.mp hκ; ⟨(p.1.1, p.1.2, κ),
      Finset.mem_filter.mpr ⟨mem_nestedRevenueStateVertices.mpr
        ⟨mem_activePastPairs.mp p.2, j, hj, hrj⟩, rfl, rfl⟩, rfl⟩) ?_
  · intro x hx
    obtain ⟨hV, hm, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, j, hj, hrj⟩ := mem_nestedRevenueStateVertices.mp hV
    exact Finset.mem_image.mpr ⟨j, hm ▸ hj, hrj⟩
  · intro _ hx₁ _ hx₂ hEq
    obtain ⟨_, hm₁, hi₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨_, hm₂, hi₂⟩ := Finset.mem_filter.mp hx₂
    exact Prod.ext (hm₁.trans hm₂.symm) (Prod.ext (hi₁.trans hi₂.symm) hEq)
  · intro x hx
    obtain ⟨_, hm, hi⟩ := Finset.mem_filter.mp hx
    exact congrArg φ (Prod.ext hm (Prod.ext hi rfl))

private theorem sum_EIdx_out_P {α : Type*} [DecidableEq α] {M : ℕ} (r : α → ℝ)
    (past : Fin M → Finset α) (x : VIdx r past) (hm : x.1.1.val + 1 < M)
    (f : Fin M → α × ℝ → α × ℝ → ℝ)
    (hf_supp : ∀ (m : Fin M) (hm' : m.val + 1 < M) u w,
      ((m, u), (⟨m.val + 1, hm'⟩, w)) ∉ nestedRevenueStateEdges r past → f m u w = 0) :
    (∑ e : EIdx r past, if e.1.1 = x.1 then f e.1.1.1 e.1.1.2 e.1.2.2 else 0) =
      ∑ w ∈ nestedRevenueStateLayer r past ⟨x.1.1.val + 1, hm⟩, f x.1.1 x.1.2 w := by
  classical
  let m' : Fin M := ⟨x.1.1.val + 1, hm⟩
  rw [Finset.sum_coe_sort (nestedRevenueStateEdges r past)
    (fun e ↦ if e.1 = x.1 then f e.1.1 e.1.2 e.2.2 else 0), ← Finset.sum_filter]
  have hsub : ((nestedRevenueStateEdges r past).filter fun e ↦ e.1 = x.1).image
      (fun e ↦ e.2.2) ⊆ nestedRevenueStateLayer r past m' := by
    intro w hw; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨heE, he1⟩ := Finset.mem_filter.mp he
    obtain ⟨_, hv2, hstep, _, _⟩ := mem_nestedRevenueStateEdges.mp heE
    exact mem_nestedRevenueStateLayer.mpr (mem_nestedRevenueStateVertices.mp
      ((Prod.ext (Fin.ext (by rw [hstep, he1])) rfl : e.2 = (m', e.2.2)) ▸ hv2))
  rw [← Finset.sum_subset hsub, Finset.sum_image]
  · refine Finset.sum_congr rfl fun e he ↦ ?_; rw [(Finset.mem_filter.mp he).2]
  · intro e₁ he₁ e₂ he₂ hEq
    obtain ⟨he₁E, h1⟩ := Finset.mem_filter.mp he₁; obtain ⟨he₂E, h2⟩ := Finset.mem_filter.mp he₂
    exact Prod.ext (h1.trans h2.symm) (Prod.ext (Fin.ext (by
      rw [(mem_nestedRevenueStateEdges.mp he₁E).2.2.1, h1,
        (mem_nestedRevenueStateEdges.mp he₂E).2.2.1, h2])) hEq)
  · intro w _ hnot
    exact hf_supp x.1.1 hm x.1.2 w fun heE ↦
      hnot (Finset.mem_image.mpr ⟨(x.1, (m', w)), Finset.mem_filter.mpr ⟨heE, rfl⟩, rfl⟩)

private theorem sum_EIdx_in_P {α : Type*} [DecidableEq α] {M : ℕ} (r : α → ℝ)
    (past : Fin M → Finset α) (x : VIdx r past) (hm : 0 < x.1.1.val)
    (f : Fin M → α × ℝ → α × ℝ → ℝ)
    (hf_supp : ∀ (m : Fin M) (hm' : m.val + 1 < M) u w,
      ((m, u), (⟨m.val + 1, hm'⟩, w)) ∉ nestedRevenueStateEdges r past → f m u w = 0) :
    (∑ e : EIdx r past, if e.1.2 = x.1 then f e.1.1.1 e.1.1.2 e.1.2.2 else 0) =
      ∑ u ∈ nestedRevenueStateLayer r past ⟨x.1.1.val - 1, by omega⟩,
        f ⟨x.1.1.val - 1, by omega⟩ u x.1.2 := by
  classical
  let m₀ : Fin M := ⟨x.1.1.val - 1, by omega⟩
  have hm₀ : m₀.val + 1 < M := by dsimp [m₀]; omega
  have hm_succ : (⟨m₀.val + 1, hm₀⟩ : Fin M) = x.1.1 := by ext; dsimp [m₀]; omega
  rw [Finset.sum_coe_sort (nestedRevenueStateEdges r past)
    (fun e ↦ if e.2 = x.1 then f e.1.1 e.1.2 e.2.2 else 0), ← Finset.sum_filter]
  have hsub : ((nestedRevenueStateEdges r past).filter fun e ↦ e.2 = x.1).image
      (fun e ↦ e.1.2) ⊆ nestedRevenueStateLayer r past m₀ := by
    intro u hu; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨heE, he2⟩ := Finset.mem_filter.mp he
    obtain ⟨hv1, _, hstep, _, _⟩ := mem_nestedRevenueStateEdges.mp heE
    have h1 : e.2.1.val = x.1.1.val := congrArg (fun t ↦ t.1.val) he2
    exact mem_nestedRevenueStateLayer.mpr (mem_nestedRevenueStateVertices.mp
      ((Prod.ext (Fin.ext (by dsimp [m₀]; omega)) rfl : e.1 = (m₀, e.1.2)) ▸ hv1))
  rw [← Finset.sum_subset hsub, Finset.sum_image]
  · refine Finset.sum_congr rfl fun e he ↦ ?_; obtain ⟨heE, he2⟩ := Finset.mem_filter.mp he
    have hstep := (mem_nestedRevenueStateEdges.mp heE).2.2.1
    have h1 : e.2.1.val = x.1.1.val := congrArg (fun t ↦ t.1.val) he2
    have hm1 : e.1.1 = m₀ := Fin.ext (by dsimp [m₀]; omega)
    rw [hm1, he2]
  · intro e₁ he₁ e₂ he₂ hEq
    obtain ⟨he₁E, h1⟩ := Finset.mem_filter.mp he₁; obtain ⟨he₂E, h2⟩ := Finset.mem_filter.mp he₂
    have h1' : e₁.2.1.val = x.1.1.val := congrArg (fun t ↦ t.1.val) h1
    have h2' : e₂.2.1.val = x.1.1.val := congrArg (fun t ↦ t.1.val) h2
    have hs1 := (mem_nestedRevenueStateEdges.mp he₁E).2.2.1
    have hs2 := (mem_nestedRevenueStateEdges.mp he₂E).2.2.1
    exact Prod.ext (Prod.ext (Fin.ext (by omega)) hEq) (h1.trans h2.symm)
  · intro u _ hnot
    exact hf_supp m₀ hm₀ u x.1.2 fun heE ↦ hnot (Finset.mem_image.mpr
      ⟨((m₀, u), x.1), Finset.mem_filter.mpr ⟨by simpa [hm_succ] using heE, rfl⟩, rfl⟩)

private noncomputable def paretoMilpMatrixFlow {α : Type*} [DecidableEq α] {M : ℕ}
    (r : α → ℝ) (past : Fin M → Finset α) (normKind : ErrNormKind) (i0 : α) :
    ((VIdx r past ⊕ EIdx r past ⊕ PIdx past ⊕ PIdx past) ⊕
      (PIdx past ⊕ PIdx past ⊕ VIdx r past ⊕ VIdx r past ⊕ VIdx r past ⊕ VIdx r past ⊕
        (Unit ⊕ Unit) ⊕ (Unit ⊕ PIdx past)) ⊕
      (VIdx r past ⊕ VIdx r past ⊕ (VIdx r past × α))) →
    ParetoContIdx r past ⊕ {i : α // i ≠ i0} → ℝ
  | .inl (.inl x) => fun col ↦ match col with
      | .inl (.inl (.inl x')) => if x' = x then -1 else 0 | _ => 0
  | .inl (.inr (.inl e)) => fun col ↦ match col with
      | .inl (.inl (.inr (.inl e'))) => if e' = e then -1 else 0 | _ => 0
  | .inl (.inr (.inr (.inl p))) => fun col ↦ match col with
      | .inl (.inl (.inr (.inr (.inl p')))) => if p' = p then -1 else 0 | _ => 0
  | .inl (.inr (.inr (.inr p))) => fun col ↦ match col with
      | .inl (.inl (.inr (.inr (.inr p')))) => if p' = p then -1 else 0 | _ => 0
  | .inr (.inl (.inl p)) => fun col ↦ match col with
      | .inl (.inl (.inl x)) => if x.1.1 = p.1.1 ∧ x.1.2.1 = p.1.2 then 1 else 0
      | .inl (.inl (.inr (.inr (.inl p')))) => if p' = p then -1 else 0
      | .inl (.inl (.inr (.inr (.inr p')))) => if p' = p then 1 else 0
      | _ => 0
  | .inr (.inl (.inr (.inl p))) => fun col ↦ match col with
      | .inl (.inl (.inl x)) => if x.1.1 = p.1.1 ∧ x.1.2.1 = p.1.2 then -1 else 0
      | .inl (.inl (.inr (.inr (.inl p')))) => if p' = p then 1 else 0
      | .inl (.inl (.inr (.inr (.inr p')))) => if p' = p then -1 else 0
      | _ => 0
  | .inr (.inl (.inr (.inr (.inl x)))) => fun col ↦ match col with
      | .inl (.inl (.inr (.inl e))) => if x.1.1.val + 1 < M ∧ e.1.1 = x.1 then 1 else 0
      | .inl (.inl (.inl x')) => if x.1.1.val + 1 < M ∧ x' = x then -1 else 0
      | _ => 0
  | .inr (.inl (.inr (.inr (.inr (.inl x))))) => fun col ↦ match col with
      | .inl (.inl (.inr (.inl e))) => if x.1.1.val + 1 < M ∧ e.1.1 = x.1 then -1 else 0
      | .inl (.inl (.inl x')) => if x.1.1.val + 1 < M ∧ x' = x then 1 else 0
      | _ => 0
  | .inr (.inl (.inr (.inr (.inr (.inr (.inl x)))))) => fun col ↦ match col with
      | .inl (.inl (.inr (.inl e))) => if 0 < x.1.1.val ∧ e.1.2 = x.1 then 1 else 0
      | .inl (.inl (.inl x')) => if 0 < x.1.1.val ∧ x' = x then -1 else 0
      | _ => 0
  | .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl x))))))) => fun col ↦ match col with
      | .inl (.inl (.inr (.inl e))) => if 0 < x.1.1.val ∧ e.1.2 = x.1 then -1 else 0
      | .inl (.inl (.inl x')) => if 0 < x.1.1.val ∧ x' = x then 1 else 0
      | _ => 0
  | .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inl .unit))))))))) => fun col ↦
      match col with | .inl (.inl (.inl x)) => if x.1.1.val = M - 1 then 1 else 0 | _ => 0
  | .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr .unit))))))))) => fun col ↦
      match col with | .inl (.inl (.inl x)) => if x.1.1.val = M - 1 then -1 else 0 | _ => 0
  | .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl .unit))))))))) => fun col ↦
      match normKind, col with
      | .l1, .inl (.inl (.inr (.inr (.inl _)))) => 1
      | .l1, .inl (.inl (.inr (.inr (.inr _)))) => 1
      | _, _ => 0
  | .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr p))))))))) => fun col ↦
      match normKind, col with
      | .lInf, .inl (.inl (.inr (.inr (.inl p')))) => if p' = p then 1 else 0
      | .lInf, .inl (.inl (.inr (.inr (.inr p')))) => if p' = p then 1 else 0
      | _, _ => 0
  | .inr (.inr (.inl xv)) => fun col ↦ match col with
      | .inl (.inl (.inl x')) =>
          if xv.1.2.1 ∈ freshAssortmentBlock past xv.1.1 ∧ xv.1.2.2 ≠ r xv.1.2.1 ∧ x' = xv
          then 1 else 0
      | .inr j =>
          if xv.1.2.1 ∈ freshAssortmentBlock past xv.1.1 ∧ xv.1.2.2 ≠ r xv.1.2.1 ∧
            j.1 = xv.1.2.1 then 1 else 0
      | _ => 0
  | .inr (.inr (.inr (.inl xv))) => fun col ↦ match col with
      | .inl (.inl (.inl x')) =>
          if xv.1.2.1 ∉ freshAssortmentBlock past xv.1.1 ∧
            xv.1.2.2 ∈ (freshAssortmentBlock past xv.1.1).image r ∧ x' = xv then 1 else 0
      | .inr j =>
          if xv.1.2.1 ∉ freshAssortmentBlock past xv.1.1 ∧
            xv.1.2.2 ∈ (freshAssortmentBlock past xv.1.1).image r ∧ j.1 = xv.1.2.1 then 1 else 0
      | _ => 0
  | .inr (.inr (.inr (.inr (xv, j)))) => fun col ↦ match col with
      | .inl (.inl (.inl x')) =>
          if j ∈ freshAssortmentBlock past xv.1.1 ∧ xv.1.2.2 = r j ∧ x' = xv then 1 else 0
      | .inr j' =>
          if j ∈ freshAssortmentBlock past xv.1.1 ∧ xv.1.2.2 = r j ∧ j'.1 = j then -1 else 0
      | _ => 0

private noncomputable def paretoMilpMatrixDual {α : Type*} [DecidableEq α] {M : ℕ}
    (r : α → ℝ) (past : Fin M → Finset α) (v : Fin M → α → ℝ) (normKind : ErrNormKind)
    (eta rMax : ℝ) (i0 : α) :
    (VIdx r past ⊕ EIdx r past ⊕
      Unit ⊕ PIdx past ⊕ PIdx past ⊕ PIdx past ⊕ PIdx past ⊕ PIdx past ⊕ Unit) →
    ParetoContIdx r past ⊕ {i : α // i ≠ i0} → ℝ
  | .inl x => fun col ↦ match col with
      | .inl (.inr (.inl p)) => if p.1 = (x.1.1, x.1.2.1) then 1 else 0
      | .inl (.inr (.inr (.inl x'))) => if x.1.1.val + 1 < M ∧ x' = x then -1 else 0
      | .inl (.inr (.inr (.inr (.inl x')))) => if 0 < x.1.1.val ∧ x' = x then -1 else 0
      | .inl (.inr (.inr (.inr (.inr (.inl (.inl .unit)))))) =>
          if x.1.1.val = M - 1 then 1 else 0
      | .inr j => -penaltyCoeffP r past rMax x.1 j.1
      | _ => 0
  | .inr (.inl e) => fun col ↦ match col with
      | .inl (.inr (.inr (.inl x'))) => if x'.1 = e.1.1 then 1 else 0
      | .inl (.inr (.inr (.inr (.inl x')))) => if x'.1 = e.1.2 then 1 else 0
      | _ => 0
  | .inr (.inr (.inl .unit)) => fun col ↦ match normKind, col with
      | .l1, .inl (.inr (.inr (.inr (.inr (.inl (.inr .unit)))))) => -1
      | _, _ => 0
  | .inr (.inr (.inr (.inl p))) => fun col ↦ match normKind, col with
      | .l1, .inl (.inr (.inl p')) => if p' = p then -1 else 0
      | .l1, .inl (.inr (.inr (.inr (.inr (.inl (.inr .unit)))))) => -1
      | _, _ => 0
  | .inr (.inr (.inr (.inr (.inl p)))) => fun col ↦ match normKind, col with
      | .l1, .inl (.inr (.inl p')) => if p' = p then 1 else 0
      | .l1, .inl (.inr (.inr (.inr (.inr (.inl (.inr .unit)))))) => -1
      | _, _ => 0
  | .inr (.inr (.inr (.inr (.inr (.inl p))))) => fun col ↦ match normKind, col with
      | .lInf, .inl (.inr (.inr (.inr (.inr (.inr p'))))) => if p' = p then -1 else 0
      | _, _ => 0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => fun col ↦ match normKind, col with
      | .lInf, .inl (.inr (.inl p')) => if p' = p then -1 else 0
      | .lInf, .inl (.inr (.inr (.inr (.inr (.inr p'))))) => if p' = p then -1 else 0
      | _, _ => 0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))) => fun col ↦ match normKind, col with
      | .lInf, .inl (.inr (.inl p')) => if p' = p then 1 else 0
      | .lInf, .inl (.inr (.inr (.inr (.inr (.inr p'))))) => if p' = p then -1 else 0
      | _, _ => 0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr .unit))))))) => fun col ↦ match col with
      | .inl (.inr (.inl p)) => -v p.1.1 p.1.2
      | .inl (.inr (.inr (.inr (.inr (.inl (.inl .unit)))))) => -1
      | .inl (.inr (.inr (.inr (.inr (.inl (.inr .unit)))))) =>
          match normKind with | .l1 => eta | .lInf => 0
      | .inl (.inr (.inr (.inr (.inr (.inr _))))) =>
          match normKind with | .l1 => 0 | .lInf => eta
      | _ => 0

private noncomputable def paretoMilpMatrix {α : Type*} [DecidableEq α] {M : ℕ}
    (r : α → ℝ) (past : Fin M → Finset α) (v : Fin M → α → ℝ) (normKind : ErrNormKind)
    (eta rMax : ℝ) (i0 : α) :
    Matrix (ParetoRowIdx r past i0) (ParetoContIdx r past ⊕ {i : α // i ≠ i0}) ℝ :=
  Matrix.of fun row ↦ match row with
    | .inl (.inl j) => fun col ↦ match col with | .inr j' => if j' = j then -1 else 0 | _ => 0
    | .inl (.inr j) => fun col ↦ match col with | .inr j' => if j' = j then 1 else 0 | _ => 0
    | .inr (.inl r1) => paretoMilpMatrixFlow r past normKind i0 r1
    | .inr (.inr r2) => paretoMilpMatrixDual r past v normKind eta rMax i0 r2

private noncomputable def paretoRowRHS {α : Type*} [DecidableEq α] {M : ℕ}
    (r : α → ℝ) (past : Fin M → Finset α) (v : Fin M → α → ℝ) (normKind : ErrNormKind)
    (eta theta rMax : ℝ) (i0 : α) : ParetoRowIdx r past i0 → ℝ
  | .inl (.inr _) => 1
  | .inr (.inl (.inr (.inl (.inl p)))) => v p.1.1 p.1.2
  | .inr (.inl (.inr (.inl (.inr (.inl p))))) => -v p.1.1 p.1.2
  | .inr (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inl .unit))))))))))) => 1
  | .inr (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr .unit))))))))))) => -1
  | .inr (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl .unit))))))))))) =>
      match normKind with | .l1 => eta | .lInf => 0
  | .inr (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _))))))))))) =>
      match normKind with | .l1 => 0 | .lInf => eta
  | .inr (.inl (.inr (.inr (.inl xv)))) =>
      if xv.1.2.1 ∈ freshAssortmentBlock past xv.1.1 ∧ xv.1.2.2 ≠ r xv.1.2.1 then
        if xv.1.2.1 = i0 then 0 else 1
      else 0
  | .inr (.inl (.inr (.inr (.inr (.inl xv))))) =>
      if xv.1.2.1 ∉ freshAssortmentBlock past xv.1.1 ∧
        xv.1.2.2 ∈ (freshAssortmentBlock past xv.1.1).image r then
        if xv.1.2.1 = i0 then 0 else 1
      else 0
  | .inr (.inl (.inr (.inr (.inr (.inr (xv, j)))))) =>
      if j ∈ freshAssortmentBlock past xv.1.1 ∧ xv.1.2.2 = r j then
        if j = i0 then 1 else 0
      else 0
  | .inr (.inr (.inl x)) =>
      (if x.1.1.val = M - 1 then x.1.2.2 else 0) +
        penaltyCoeffP r past rMax x.1 i0 +
        ∑ j ∈ freshAssortmentBlock past x.1.1, if r j = x.1.2.2 then rMax else 0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr .unit))))))))) => -theta
  | _ => 0

private theorem paretoMilpMatrix_mulVec_inl {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (r : α → ℝ) (past : Fin M → Finset α) (v : Fin M → α → ℝ) (normKind : ErrNormKind)
    (eta rMax : ℝ) (i0 : α) (w : ParetoContIdx r past ⊕ {i : α // i ≠ i0} → ℝ) :
    (∀ j : {i : α // i ≠ i0},
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w) (.inl (.inl j)) = -w (.inr j)) ∧
    (∀ j : {i : α // i ≠ i0},
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w) (.inl (.inr j)) = w (.inr j)) := by
  classical
  constructor <;> intro j <;>
  · simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix, paretoMilpMatrixFlow,
    paretoMilpMatrixDual, Matrix.of_apply, Fintype.sum_sum_type,
      zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single j] <;> [simp; (intro j' _ hne; simp [hne]);
      (intro hnot; exact absurd (Finset.mem_univ _) hnot)]

private theorem paretoMilpMatrix_mulVec_primalNonneg {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℕ} (r : α → ℝ) (past : Fin M → Finset α) (v : Fin M → α → ℝ)
    (normKind : ErrNormKind) (eta rMax : ℝ) (i0 : α)
    (w : ParetoContIdx r past ⊕ {i : α // i ≠ i0} → ℝ) :
    (∀ x : VIdx r past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inl (.inl x)))) = -w (.inl (.inl (.inl x)))) ∧
    (∀ e : EIdx r past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inl (.inr (.inl e))))) = -w (.inl (.inl (.inr (.inl e))))) ∧
    (∀ p : PIdx past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inl (.inr (.inr (.inl p)))))) =
          -w (.inl (.inl (.inr (.inr (.inl p)))))) ∧
    (∀ p : PIdx past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inl (.inr (.inr (.inr p)))))) =
          -w (.inl (.inl (.inr (.inr (.inr p)))))) := by
  classical
  refine ⟨fun x ↦ ?_, fun e ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩ <;>
    simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix, paretoMilpMatrixFlow,
      paretoMilpMatrixDual, Matrix.of_apply, Fintype.sum_sum_type,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  · rw [Finset.sum_eq_single x] <;>
      [simp; (intro _ _ h; simp [h]); exact fun h ↦ absurd (Finset.mem_univ _) h]
  · rw [Finset.sum_eq_single e] <;>
      [simp; (intro _ _ h; simp [h]); exact fun h ↦ absurd (Finset.mem_univ _) h]
  · rw [Finset.sum_eq_single p] <;>
      [simp; (intro _ _ h; simp [h]); exact fun h ↦ absurd (Finset.mem_univ _) h]
  · rw [Finset.sum_eq_single p] <;>
      [simp; (intro _ _ h; simp [h]); exact fun h ↦ absurd (Finset.mem_univ _) h]

private noncomputable def decG {α : Type*} [DecidableEq α] {M : ℕ} (r : α → ℝ)
    (past : Fin M → Finset α) {i0 : α} (w : ParetoContIdx r past ⊕ {i : α // i ≠ i0} → ℝ)
    (m : Fin M) (u : α × ℝ) : ℝ :=
  if h : (m, u) ∈ nestedRevenueStateVertices r past then w (.inl (.inl (.inl ⟨(m, u), h⟩)))
  else 0

private noncomputable def decF {α : Type*} [DecidableEq α] {M : ℕ} (r : α → ℝ)
    (past : Fin M → Finset α) {i0 : α} (w : ParetoContIdx r past ⊕ {i : α // i ≠ i0} → ℝ)
    (m : Fin M) (u z : α × ℝ) : ℝ :=
  if h : ∃ hm : m.val + 1 < M, ((m, u), (⟨m.val + 1, hm⟩, z)) ∈ nestedRevenueStateEdges r past
  then w (.inl (.inl (.inr (.inl ⟨((m, u), (⟨m.val + 1, h.1⟩, z)), h.2⟩)))) else 0

private theorem decF_supp {α : Type*} [DecidableEq α] {M : ℕ} (r : α → ℝ)
    (past : Fin M → Finset α) {i0 : α} (w : ParetoContIdx r past ⊕ {i : α // i ≠ i0} → ℝ)
    (m : Fin M) (hm : m.val + 1 < M) (u z : α × ℝ)
    (hnot : ((m, u), (⟨m.val + 1, hm⟩, z)) ∉ nestedRevenueStateEdges r past) :
    decF r past w m u z = 0 := by
  classical
  dsimp [decF]
  rw [dite_eq_right_iff]
  rintro ⟨hm', he⟩
  exact False.elim (hnot he)

private theorem decF_eval {α : Type*} [DecidableEq α] {M : ℕ} (r : α → ℝ)
    (past : Fin M → Finset α) {i0 : α} (w : ParetoContIdx r past ⊕ {i : α // i ≠ i0} → ℝ)
    (e : EIdx r past) :
    decF r past w e.1.1.1 e.1.1.2 e.1.2.2 = w (.inl (.inl (.inr (.inl e)))) := by
  classical
  have hstep := (mem_nestedRevenueStateEdges.mp e.2).2.2.1
  have hm : e.1.1.1.val + 1 < M := hstep ▸ e.1.2.1.isLt
  have hm_eq : (⟨e.1.1.1.val + 1, hm⟩ : Fin M) = e.1.2.1 := Fin.ext hstep.symm
  have he' : ((e.1.1.1, e.1.1.2), (⟨e.1.1.1.val + 1, hm⟩, e.1.2.2)) ∈
      nestedRevenueStateEdges r past := by
    have h1 : (e.1.1.1, e.1.1.2) = e.1.1 := Prod.ext rfl rfl
    have h2 : (⟨e.1.1.1.val + 1, hm⟩, e.1.2.2) = e.1.2 := Prod.ext hm_eq rfl
    rw [h1, h2]; exact e.2
  dsimp [decF]
  rw [dite_eq_left ⟨hm, he'⟩]
  have hE : (⟨((e.1.1.1, e.1.1.2), (⟨e.1.1.1.val + 1, hm⟩, e.1.2.2)), he'⟩ : EIdx r past) = e :=
    Subtype.ext (Prod.ext rfl (Prod.ext hm_eq rfl))
  rw [hE]

private theorem sum_ne_single_P {α : Type*} [Fintype α] [DecidableEq α] (i0 a : α) (c : ℝ)
    (hc : Prop) [Decidable hc] (f : {i : α // i ≠ i0} → ℝ) :
    (∑ j' : {i : α // i ≠ i0}, (if hc ∧ j'.1 = a then c else 0) * f j') =
      if hc then if h : a = i0 then 0 else c * f ⟨a, h⟩ else 0 := by
  split_ifs with h1 h0
  · refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have hne : j'.1 ≠ a := h0 ▸ j'.2; simp [hne]
  · rw [Finset.sum_eq_single ⟨a, h0⟩]
    · simp [h1]
    · intro j' _ hne; have hne' : j'.1 ≠ a := fun h ↦ hne (Subtype.ext h); simp [hne']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp [h1]

private theorem sum_vidx_single_P {α : Type*} [DecidableEq α] {M : ℕ} (r : α → ℝ)
    (past : Fin M → Finset α) (xv : VIdx r past) (c : ℝ) (hc : Prop) [Decidable hc]
    (f : VIdx r past → ℝ) :
    (∑ x' : VIdx r past, (if hc ∧ x' = xv then c else 0) * f x') =
      if hc then c * f xv else 0 := by
  rw [Finset.sum_eq_single xv]
  · by_cases h : hc <;> simp [h]
  · intro x' _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private theorem sum_pidx_single_P {α : Type*} [DecidableEq α] {M : ℕ}
    (past : Fin M → Finset α) (p : PIdx past) (c : ℝ) (f : PIdx past → ℝ) :
    (∑ p' : PIdx past, (if p' = p then c else 0) * f p') = c * f p := by
  rw [Finset.sum_eq_single p] <;> [simp; (intro p' _ hne; simp [hne]);
    exact fun h ↦ absurd (Finset.mem_univ _) h]

private theorem paretoMilpMatrixFlow_neg {α : Type*} [DecidableEq α] {M : ℕ}
    (r : α → ℝ) (past : Fin M → Finset α) (normKind : ErrNormKind) (i0 : α) :
    (∀ (p : PIdx past) col,
      paretoMilpMatrixFlow r past normKind i0 (.inr (.inl (.inr (.inl p)))) col =
        -paretoMilpMatrixFlow r past normKind i0 (.inr (.inl (.inl p))) col) ∧
    (∀ (x : VIdx r past) col,
      paretoMilpMatrixFlow r past normKind i0 (.inr (.inl (.inr (.inr (.inr (.inl x)))))) col =
        -paretoMilpMatrixFlow r past normKind i0 (.inr (.inl (.inr (.inr (.inl x))))) col) ∧
    (∀ (x : VIdx r past) col,
      paretoMilpMatrixFlow r past normKind i0
          (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) col =
        -paretoMilpMatrixFlow r past normKind i0
          (.inr (.inl (.inr (.inr (.inr (.inr (.inl x))))))) col) ∧
    (∀ col,
      paretoMilpMatrixFlow r past normKind i0
          (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr .unit)))))))))) col =
        -paretoMilpMatrixFlow r past normKind i0
          (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inl .unit)))))))))) col) := by
  refine ⟨fun p col ↦ ?_, fun x col ↦ ?_, fun x col ↦ ?_, fun col ↦ ?_⟩ <;>
    · rcases col with (((x' | e' | q | q) | (q | x' | x' | (u | u) | q)) | j) <;>
        simp [paretoMilpMatrixFlow]
      all_goals split_ifs <;> norm_num

private theorem mulVec_neg_flow {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (r : α → ℝ) (past : Fin M → Finset α) (v : Fin M → α → ℝ) (normKind : ErrNormKind)
    (eta rMax : ℝ) (i0 : α) (r₁ r₂)
    (h : ∀ col, paretoMilpMatrixFlow r past normKind i0 r₂ col =
      -paretoMilpMatrixFlow r past normKind i0 r₁ col)
    (w : ParetoContIdx r past ⊕ {i : α // i ≠ i0} → ℝ) :
    (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w) (.inr (.inl r₂)) =
      -(paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w) (.inr (.inl r₁)) := by
  simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix, Matrix.of_apply, h, neg_mul,
    Finset.sum_neg_distrib]

private theorem paretoMilpMatrix_mulVec_flow {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    [NeZero M] (r : α → ℝ) (past : Fin M → Finset α) (v : Fin M → α → ℝ)
    (normKind : ErrNormKind) (eta rMax : ℝ) (i0 : α)
    (w : ParetoContIdx r past ⊕ {i : α // i ≠ i0} → ℝ) :
    (∀ p : PIdx past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inr (.inl (.inl p))))) =
        (∑ κ ∈ (past p.1.1).image r, decG r past w p.1.1 (p.1.2, κ)) -
          (w (.inl (.inl (.inr (.inr (.inl p))))) - w (.inl (.inl (.inr (.inr (.inr p))))))) ∧
    (∀ p : PIdx past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inr (.inl (.inr (.inl p)))))) =
        -(∑ κ ∈ (past p.1.1).image r, decG r past w p.1.1 (p.1.2, κ)) +
          (w (.inl (.inl (.inr (.inr (.inl p))))) - w (.inl (.inl (.inr (.inr (.inr p))))))) ∧
    (∀ x : VIdx r past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inr (.inl (.inr (.inr (.inl x))))))) =
        if hm : x.1.1.val + 1 < M then
          (∑ z ∈ nestedRevenueStateLayer r past ⟨x.1.1.val + 1, hm⟩,
            decF r past w x.1.1 x.1.2 z) - w (.inl (.inl (.inl x)))
        else 0) ∧
    (∀ x : VIdx r past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inr (.inl (.inr (.inr (.inr (.inl x)))))))) =
        if hm : x.1.1.val + 1 < M then
          -(∑ z ∈ nestedRevenueStateLayer r past ⟨x.1.1.val + 1, hm⟩,
            decF r past w x.1.1 x.1.2 z) + w (.inl (.inl (.inl x)))
        else 0) ∧
    (∀ x : VIdx r past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inl x))))))))) =
        if hm : 0 < x.1.1.val then
          (∑ u ∈ nestedRevenueStateLayer r past ⟨x.1.1.val - 1, by omega⟩,
            decF r past w ⟨x.1.1.val - 1, by omega⟩ u x.1.2) - w (.inl (.inl (.inl x)))
        else 0) ∧
    (∀ x : VIdx r past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) =
        if hm : 0 < x.1.1.val then
          -(∑ u ∈ nestedRevenueStateLayer r past ⟨x.1.1.val - 1, by omega⟩,
            decF r past w ⟨x.1.1.val - 1, by omega⟩ u x.1.2) + w (.inl (.inl (.inl x)))
        else 0) ∧
    ((paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inl .unit)))))))))))) =
      ∑ u ∈ nestedRevenueStateLayer r past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩,
        decG r past w ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ u) ∧
    ((paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr .unit)))))))))))) =
      -∑ u ∈ nestedRevenueStateLayer r past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩,
        decG r past w ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ u) ∧
    ((paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl .unit)))))))))))) =
      match normKind with
      | .l1 => ∑ p : PIdx past,
          (w (.inl (.inl (.inr (.inr (.inl p))))) + w (.inl (.inl (.inr (.inr (.inr p))))))
      | .lInf => 0) ∧
    (∀ p : PIdx past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))))))))) =
      match normKind with
      | .l1 => 0
      | .lInf =>
          w (.inl (.inl (.inr (.inr (.inl p))))) + w (.inl (.inl (.inr (.inr (.inr p)))))) := by
  classical
  have hp1 : ∀ p : PIdx past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inr (.inl (.inl p))))) =
        (∑ κ ∈ (past p.1.1).image r, decG r past w p.1.1 (p.1.2, κ)) -
          (w (.inl (.inl (.inr (.inr (.inl p))))) - w (.inl (.inl (.inr (.inr (.inr p)))))) := by
    intro p
    simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix, paretoMilpMatrixFlow, Matrix.of_apply,
      Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero]
    have hg : (∑ x : VIdx r past,
        (if x.1.1 = p.1.1 ∧ x.1.2.1 = p.1.2 then (1 : ℝ) else 0) * w (.inl (.inl (.inl x)))) =
        ∑ κ ∈ (past p.1.1).image r, decG r past w p.1.1 (p.1.2, κ) := by
      rw [← sum_VIdx_eq_image_r_P r past p (fun t ↦ decG r past w t.1 t.2)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp [decG]; rw [dite_eq_left x.2]; split_ifs <;> simp
    rw [hg, sum_pidx_single_P past, sum_pidx_single_P past]; ring
  have hout1 : ∀ x : VIdx r past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inr (.inl (.inr (.inr (.inl x))))))) =
        if hm : x.1.1.val + 1 < M then
          (∑ z ∈ nestedRevenueStateLayer r past ⟨x.1.1.val + 1, hm⟩,
            decF r past w x.1.1 x.1.2 z) - w (.inl (.inl (.inl x)))
        else 0 := by
    intro x
    simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix, paretoMilpMatrixFlow, Matrix.of_apply,
      Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero]
    split_ifs with hm
    · have hf : (∑ e : EIdx r past,
          (if x.1.1.val + 1 < M ∧ e.1.1 = x.1 then (1 : ℝ) else 0) *
            w (.inl (.inl (.inr (.inl e))))) =
          ∑ z ∈ nestedRevenueStateLayer r past ⟨x.1.1.val + 1, hm⟩,
            decF r past w x.1.1 x.1.2 z := by
        rw [← sum_EIdx_out_P r past x hm (decF r past w) (decF_supp r past w)]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [decF_eval]; simp only [hm, true_and]; split_ifs <;> simp
      rw [hf, sum_vidx_single_P r past]; simp [hm]; ring
    · simp [hm]
  have hin1 : ∀ x : VIdx r past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inl x))))))))) =
        if hm : 0 < x.1.1.val then
          (∑ u ∈ nestedRevenueStateLayer r past ⟨x.1.1.val - 1, by omega⟩,
            decF r past w ⟨x.1.1.val - 1, by omega⟩ u x.1.2) - w (.inl (.inl (.inl x)))
        else 0 := by
    intro x
    simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix, paretoMilpMatrixFlow, Matrix.of_apply,
      Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero]
    split_ifs with hm
    · have hf : (∑ e : EIdx r past,
          (if 0 < x.1.1.val ∧ e.1.2 = x.1 then (1 : ℝ) else 0) *
            w (.inl (.inl (.inr (.inl e))))) =
          ∑ u ∈ nestedRevenueStateLayer r past ⟨x.1.1.val - 1, by omega⟩,
            decF r past w ⟨x.1.1.val - 1, by omega⟩ u x.1.2 := by
        rw [← sum_EIdx_in_P r past x hm (decF r past w) (decF_supp r past w)]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [decF_eval]; simp only [hm, true_and]; split_ifs <;> simp
      rw [hf, sum_vidx_single_P r past]; simp [hm]; ring
    · simp [hm]
  have hlast1 : (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inl .unit)))))))))))) =
      ∑ u ∈ nestedRevenueStateLayer r past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩,
        decG r past w ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ u := by
    simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix, paretoMilpMatrixFlow, Matrix.of_apply,
      Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero]
    rw [← sum_VIdx_eq_layer_last_P r past (fun t ↦ decG r past w t.1 t.2)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [decG]; rw [dite_eq_left x.2]; split_ifs <;> simp
  refine ⟨hp1, fun p ↦ ?_, hout1, fun x ↦ ?_, hin1, fun x ↦ ?_, hlast1, ?_, ?_, fun p ↦ ?_⟩
  · rw [mulVec_neg_flow r past v normKind eta rMax i0 _ _
      ((paretoMilpMatrixFlow_neg r past normKind i0).1 p) w, hp1 p]; ring
  · rw [mulVec_neg_flow r past v normKind eta rMax i0 _ _
      ((paretoMilpMatrixFlow_neg r past normKind i0).2.1 x) w, hout1 x]; split_ifs <;> ring
  · rw [mulVec_neg_flow r past v normKind eta rMax i0 _ _
      ((paretoMilpMatrixFlow_neg r past normKind i0).2.2.1 x) w, hin1 x]; split_ifs <;> ring
  · rw [mulVec_neg_flow r past v normKind eta rMax i0 _ _
      ((paretoMilpMatrixFlow_neg r past normKind i0).2.2.2) w, hlast1]
  · cases normKind
    · simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix, paretoMilpMatrixFlow, Matrix.of_apply,
        Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add, add_zero, one_mul]
      rw [Finset.sum_add_distrib]
    · simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix, paretoMilpMatrixFlow, Matrix.of_apply,
        zero_mul, Finset.sum_const_zero]
  · cases normKind
    · simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix, paretoMilpMatrixFlow, Matrix.of_apply,
        zero_mul, Finset.sum_const_zero]
    · simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix, paretoMilpMatrixFlow, Matrix.of_apply,
        Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
      rw [sum_pidx_single_P past, sum_pidx_single_P past]; ring

private theorem paretoMilpMatrix_mulVec_blocked {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (r : α → ℝ) (past : Fin M → Finset α) (v : Fin M → α → ℝ) (normKind : ErrNormKind)
    (eta rMax : ℝ) (i0 : α) (w : ParetoContIdx r past ⊕ {i : α // i ≠ i0} → ℝ) :
    (∀ xv : VIdx r past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inr (.inr (.inl xv))))) =
        if xv.1.2.1 ∈ freshAssortmentBlock past xv.1.1 ∧ xv.1.2.2 ≠ r xv.1.2.1 then
          w (.inl (.inl (.inl xv))) +
            (if h : xv.1.2.1 = i0 then 0 else w (.inr ⟨xv.1.2.1, h⟩))
        else 0) ∧
    (∀ xv : VIdx r past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inr (.inr (.inr (.inl xv)))))) =
        if xv.1.2.1 ∉ freshAssortmentBlock past xv.1.1 ∧
            xv.1.2.2 ∈ (freshAssortmentBlock past xv.1.1).image r then
          w (.inl (.inl (.inl xv))) +
            (if h : xv.1.2.1 = i0 then 0 else w (.inr ⟨xv.1.2.1, h⟩))
        else 0) ∧
    (∀ (xv : VIdx r past) (j : α),
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inl (.inr (.inr (.inr (.inr (xv, j))))))) =
        if j ∈ freshAssortmentBlock past xv.1.1 ∧ xv.1.2.2 = r j then
          w (.inl (.inl (.inl xv))) - (if h : j = i0 then 0 else w (.inr ⟨j, h⟩))
        else 0) := by
  classical
  refine ⟨fun xv ↦ ?_, fun xv ↦ ?_, fun xv j ↦ ?_⟩ <;>
    · simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix, paretoMilpMatrixFlow, Matrix.of_apply,
        Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero, ← and_assoc]
      rw [sum_vidx_single_P r past, sum_ne_single_P i0]; split_ifs <;> ring

private theorem paretoMilpMatrix_mulVec_dual {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (r : α → ℝ) (past : Fin M → Finset α) (v : Fin M → α → ℝ) (normKind : ErrNormKind)
    (eta rMax : ℝ) (i0 : α) (w : ParetoContIdx r past ⊕ {i : α // i ≠ i0} → ℝ) :
    (∀ x : VIdx r past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w) (.inr (.inr (.inl x))) =
        w (.inl (.inr (.inl ⟨(x.1.1, x.1.2.1), mem_activePastPairs.mpr
          (mem_nestedRevenueStateVertices.mp x.2).1⟩))) -
        (if x.1.1.val + 1 < M then w (.inl (.inr (.inr (.inl x)))) else 0) -
        (if 0 < x.1.1.val then w (.inl (.inr (.inr (.inr (.inl x))))) else 0) +
        (if x.1.1.val = M - 1 then
          w (.inl (.inr (.inr (.inr (.inr (.inl (.inl .unit))))))) else 0) -
        ∑ j : {i : α // i ≠ i0}, penaltyCoeffP r past rMax x.1 j.1 * w (.inr j)) ∧
    (∀ e : EIdx r past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inr (.inr (.inl e)))) =
        w (.inl (.inr (.inr (.inl ⟨e.1.1, (mem_nestedRevenueStateEdges.mp e.2).1⟩)))) +
        w (.inl (.inr (.inr (.inr (.inl ⟨e.1.2, (mem_nestedRevenueStateEdges.mp e.2).2.1⟩)))))) ∧
    ((paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inr (.inr (.inr (.inl .unit))))) =
      match normKind with
      | .l1 => -w (.inl (.inr (.inr (.inr (.inr (.inl (.inr .unit)))))))
      | .lInf => 0) ∧
    (∀ p : PIdx past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inr (.inr (.inr (.inr (.inl p)))))) =
      match normKind with
      | .l1 => -w (.inl (.inr (.inl p))) -
          w (.inl (.inr (.inr (.inr (.inr (.inl (.inr .unit)))))))
      | .lInf => 0) ∧
    (∀ p : PIdx past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))) =
      match normKind with
      | .l1 => w (.inl (.inr (.inl p))) -
          w (.inl (.inr (.inr (.inr (.inr (.inl (.inr .unit)))))))
      | .lInf => 0) ∧
    (∀ p : PIdx past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))) =
      match normKind with
      | .l1 => 0
      | .lInf => -w (.inl (.inr (.inr (.inr (.inr (.inr p))))))) ∧
    (∀ p : PIdx past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))))) =
      match normKind with
      | .l1 => 0
      | .lInf => -w (.inl (.inr (.inl p))) -
          w (.inl (.inr (.inr (.inr (.inr (.inr p))))))) ∧
    (∀ p : PIdx past,
      (paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))))) =
      match normKind with
      | .l1 => 0
      | .lInf => w (.inl (.inr (.inl p))) -
          w (.inl (.inr (.inr (.inr (.inr (.inr p))))))) ∧
    ((paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w)
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr .unit)))))))))) =
      -(∑ p : PIdx past, v p.1.1 p.1.2 * w (.inl (.inr (.inl p)))) -
        w (.inl (.inr (.inr (.inr (.inr (.inl (.inl .unit))))))) +
        match normKind with
        | .l1 => eta * w (.inl (.inr (.inr (.inr (.inr (.inl (.inr .unit)))))))
        | .lInf => eta * ∑ p : PIdx past, w (.inl (.inr (.inr (.inr (.inr (.inr p))))))) := by
  classical
  refine ⟨fun x ↦ ?_, fun e ↦ ?_, ?_, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_,
    fun p ↦ ?_, fun p ↦ ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix, paretoMilpMatrixDual, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, zero_mul, Finset.sum_const_zero, zero_add,
      add_zero]
    have hp : (∑ p : PIdx past,
        (if p.1 = (x.1.1, x.1.2.1) then (1 : ℝ) else 0) * w (.inl (.inr (.inl p)))) =
        w (.inl (.inr (.inl ⟨(x.1.1, x.1.2.1), mem_activePastPairs.mpr
          (mem_nestedRevenueStateVertices.mp x.2).1⟩))) := by
      rw [Finset.sum_eq_single ⟨(x.1.1, x.1.2.1),
        mem_activePastPairs.mpr (mem_nestedRevenueStateVertices.mp x.2).1⟩]
      · simp
      · intro p _ hne; have hnot : p.1 ≠ (x.1.1, x.1.2.1) :=
        fun h ↦ hne (Subtype.ext h); simp [hnot]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hβ : (∑ x' : VIdx r past, (if x.1.1.val + 1 < M ∧ x' = x then (-1 : ℝ) else 0) *
          w (.inl (.inr (.inr (.inl x'))))) =
        -(if x.1.1.val + 1 < M then w (.inl (.inr (.inr (.inl x)))) else 0) := by
      rw [Finset.sum_eq_single x]
      · by_cases h1 : x.1.1.val + 1 < M <;> simp [h1]
      · intro _ _ h; simp [h]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hγ : (∑ x' : VIdx r past, (if 0 < x.1.1.val ∧ x' = x then (-1 : ℝ) else 0) *
          w (.inl (.inr (.inr (.inr (.inl x')))))) =
        -(if 0 < x.1.1.val then w (.inl (.inr (.inr (.inr (.inl x))))) else 0) := by
      rw [Finset.sum_eq_single x]
      · by_cases h1 : 0 < x.1.1.val <;> simp [h1]
      · intro _ _ h; simp [h]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hμ : (if x.1.1.val = M - 1 then (1 : ℝ) else 0) *
          w (.inl (.inr (.inr (.inr (.inr (.inl (.inl .unit))))))) =
        if x.1.1.val = M - 1 then w (.inl (.inr (.inr (.inr (.inr (.inl (.inl .unit)))))))
        else 0 := by split_ifs <;> simp
    have hx_pen : (∑ j : {i : α // i ≠ i0}, (-penaltyCoeffP r past rMax x.1 j.1) * w (.inr j)) =
        -∑ j : {i : α // i ≠ i0}, penaltyCoeffP r past rMax x.1 j.1 * w (.inr j) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hp, hβ, hγ, hμ, hx_pen]; ring
  · have he := mem_nestedRevenueStateEdges.mp e.2
    simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix, paretoMilpMatrixDual, Matrix.of_apply,
      Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    have hβ : (∑ x' : VIdx r past,
        (if x'.1 = e.1.1 then (1 : ℝ) else 0) * w (.inl (.inr (.inr (.inl x'))))) =
        w (.inl (.inr (.inr (.inl ⟨e.1.1, he.1⟩)))) := by
      rw [Finset.sum_eq_single ⟨e.1.1, he.1⟩]
      · simp
      · intro x' _ hne; have hnot : x'.1 ≠ e.1.1 := fun h ↦ hne (Subtype.ext h); simp [hnot]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hγ : (∑ x' : VIdx r past,
        (if x'.1 = e.1.2 then (1 : ℝ) else 0) * w (.inl (.inr (.inr (.inr (.inl x')))))) =
        w (.inl (.inr (.inr (.inr (.inl ⟨e.1.2, he.2.1⟩))))) := by
      rw [Finset.sum_eq_single ⟨e.1.2, he.2.1⟩]
      · simp
      · intro x' _ hne; have hnot : x'.1 ≠ e.1.2 := fun h ↦ hne (Subtype.ext h); simp [hnot]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hβ, hγ]
  · cases normKind <;> simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix,
      paretoMilpMatrixDual, Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_unique, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero, neg_one_mul]
  · cases normKind <;> simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix,
      paretoMilpMatrixDual, Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_unique, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero, neg_one_mul]
    rw [sum_pidx_single_P past]; ring
  · cases normKind <;> simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix,
      paretoMilpMatrixDual, Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_unique, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero, neg_one_mul]
    rw [sum_pidx_single_P past]; ring
  · cases normKind <;> simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix,
      paretoMilpMatrixDual, Matrix.of_apply, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero]
    rw [sum_pidx_single_P past]; ring
  · cases normKind <;> simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix,
      paretoMilpMatrixDual, Matrix.of_apply, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero]
    rw [sum_pidx_single_P past, sum_pidx_single_P past]; ring
  · cases normKind <;> simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix,
      paretoMilpMatrixDual, Matrix.of_apply, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero]
    rw [sum_pidx_single_P past, sum_pidx_single_P past]; ring
  · have h1 : (∑ x : PIdx past, -(v x.1.1 x.1.2 * w (.inl (.inr (.inl x))))) =
        ∑ x : PIdx past, (-v x.1.1 x.1.2) * w (.inl (.inr (.inl x))) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    cases normKind <;> simp only [Matrix.mulVec, dotProduct, paretoMilpMatrix,
      paretoMilpMatrixDual, Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_unique, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero, neg_one_mul]
    · rw [← Finset.sum_neg_distrib, h1]; ring
    · rw [← Finset.sum_neg_distrib, Finset.mul_sum, h1]; ring

private noncomputable def paretoCost {α : Type*} [DecidableEq α] {M : ℕ} (r : α → ℝ)
    (past : Fin M → Finset α) (i0 : α) :
    ParetoContIdx r past ⊕ {i : α // i ≠ i0} → ℝ
  | .inl (.inl (.inl x)) => if x.1.1.val = M - 1 then x.1.2.2 else 0
  | _ => 0

private theorem paretoCost_dotProduct {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    [NeZero M] (r : α → ℝ) (past : Fin M → Finset α) (i0 : α)
    (w : ParetoContIdx r past ⊕ {i : α // i ≠ i0} → ℝ) :
    paretoCost r past i0 ⬝ᵥ w = nestedCompactLPObj r past (decG r past w) := by
  classical
  simp only [dotProduct, paretoCost, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero,
    add_zero]
  rw [nestedCompactLPObj_def,
    ← sum_VIdx_eq_layer_last_P r past (fun x ↦ x.2.2 * decG r past w x.1 x.2)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp [decG]; rw [dite_eq_left x.2]; split_ifs <;> ring

private theorem pareto_dualObj_eq {α : Type*} {M : ℕ} (past : Fin M → Finset α)
    (v : Fin M → α → ℝ) (normKind : ErrNormKind) (eta : ℝ)
    (αv : Fin M → α → ℝ) (μ z : ℝ) (ζ : Fin M → α → ℝ) :
    (∑ p : PIdx past, v p.1.1 p.1.2 * αv p.1.1 p.1.2) + μ -
      (match normKind with | .l1 => eta * z | .lInf => eta * ∑ p : PIdx past, ζ p.1.1 p.1.2) =
      penalizedFlowDualObj past v normKind eta αv μ z ζ := by
  classical
  cases normKind
  · rw [penalizedFlowDualObj_l1, ← Finset.sum_coe_sort (activePastPairs past)]
  · rw [penalizedFlowDualObj_lInf]
    simp_rw [← Finset.sum_coe_sort (activePastPairs past)]

private theorem paretoMilp_encode {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ} [NeZero M]
    (r : α → ℝ) (past : Fin M → Finset α) (v : Fin M → α → ℝ) (normKind : ErrNormKind)
    (eta theta rMax : ℝ) (i0 : α) (hActNe : (activePastPairs past).Nonempty)
    {x : α → ℝ} {g : Fin M → α × ℝ → ℝ} {f : Fin M → α × ℝ → α × ℝ → ℝ}
    {eps : Fin M → α → ℝ} {αv : Fin M → α → ℝ} {β γ : Fin M × α × ℝ → ℝ} {μ z : ℝ}
    {ζ : Fin M → α → ℝ}
    (hfeas : IsNestedParetoMILPFeasible r past i0 v normKind eta theta rMax
      x g f eps αv β γ μ z ζ) :
    ∃ w0 : ParetoContIdx r past ⊕ {i : α // i ≠ i0} → ℝ,
      paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w0 ≤
        paretoRowRHS r past v normKind eta theta rMax i0 ∧
      (∀ j, IsBinary (w0 (.inr j))) ∧
      paretoCost r past i0 ⬝ᵥ w0 = nestedCompactLPObj r past g := by
  classical
  obtain ⟨hx_bin, hx_i0, hrel, hlin, hd, htheta'⟩ := hfeas
  obtain ⟨hg0, hf0, hg_supp, hf_supp, hmarg, hout, hin, hlast, hnorm⟩ :=
    isNestedRelaxedFlowFeasible_iff.mp hrel
  obtain ⟨hb1, hb2, hb3⟩ := isNestedLinearBlockedBounds_iff.mp hlin
  let w0 : ParetoContIdx r past ⊕ {i : α // i ≠ i0} → ℝ
    | .inl (.inl (.inl xV)) => g xV.1.1 xV.1.2
    | .inl (.inl (.inr (.inl e))) => f e.1.1.1 e.1.1.2 e.1.2.2
    | .inl (.inl (.inr (.inr (.inl p)))) => max (eps p.1.1 p.1.2) 0
    | .inl (.inl (.inr (.inr (.inr p)))) => max (-eps p.1.1 p.1.2) 0
    | .inl (.inr (.inl p)) => αv p.1.1 p.1.2
    | .inl (.inr (.inr (.inl xV))) => β xV.1
    | .inl (.inr (.inr (.inr (.inl xV)))) => γ xV.1
    | .inl (.inr (.inr (.inr (.inr (.inl (.inl .unit)))))) => μ
    | .inl (.inr (.inr (.inr (.inr (.inl (.inr .unit)))))) => z
    | .inl (.inr (.inr (.inr (.inr (.inr p))))) => ζ p.1.1 p.1.2
    | .inr j => x j.1
  have hdecG : ∀ m u, decG r past w0 m u = g m u := fun m u ↦ by
    dsimp [decG]; split_ifs with hv
    · rfl
    · exact (hg_supp m u hv).symm
  have hdecG_fn : decG r past w0 = g := funext fun m ↦ funext fun u ↦ hdecG m u
  have hdecF : ∀ (m : Fin M) (hm : m.val + 1 < M) u y, decF r past w0 m u y = f m u y :=
    fun m hm u y ↦ by
      dsimp [decF]; split_ifs with he
      · rfl
      · exact (hf_supp m hm u y fun he' ↦ he ⟨hm, he'⟩).symm
  have heps : ∀ p : PIdx past, w0 (.inl (.inl (.inr (.inr (.inl p))))) -
      w0 (.inl (.inl (.inr (.inr (.inr p))))) = eps p.1.1 p.1.2 := fun p ↦ by
    dsimp [w0]; rcases le_total (eps p.1.1 p.1.2) 0 with h | h <;> simp [h]
  have habs : ∀ p : PIdx past, w0 (.inl (.inl (.inr (.inr (.inl p))))) +
      w0 (.inl (.inl (.inr (.inr (.inr p))))) = |eps p.1.1 p.1.2| := fun p ↦ by
    dsimp [w0]; rcases le_total (eps p.1.1 p.1.2) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
  have hinl := paretoMilpMatrix_mulVec_inl r past v normKind eta rMax i0 w0
  have hpn := paretoMilpMatrix_mulVec_primalNonneg r past v normKind eta rMax i0 w0
  have hfl := paretoMilpMatrix_mulVec_flow r past v normKind eta rMax i0 w0
  have hbl := paretoMilpMatrix_mulVec_blocked r past v normKind eta rMax i0 w0
  have hdu := paretoMilpMatrix_mulVec_dual r past v normKind eta rMax i0 w0
  have hout_sum : ∀ (xV : VIdx r past) (hm : xV.1.1.val + 1 < M),
      (∑ z ∈ nestedRevenueStateLayer r past ⟨xV.1.1.val + 1, hm⟩,
        decF r past w0 xV.1.1 xV.1.2 z) = g xV.1.1 xV.1.2 := fun xV hm ↦ by
    have hxL := mem_nestedRevenueStateLayer.mpr (mem_nestedRevenueStateVertices.mp xV.2)
    rw [Finset.sum_congr rfl fun z _ ↦ hdecF xV.1.1 hm xV.1.2 z]; exact hout _ hm _ hxL
  have hin_sum : ∀ (xV : VIdx r past) (hm : 0 < xV.1.1.val),
      (∑ u ∈ nestedRevenueStateLayer r past ⟨xV.1.1.val - 1, by omega⟩,
        decF r past w0 ⟨xV.1.1.val - 1, by omega⟩ u xV.1.2) = g xV.1.1 xV.1.2 := fun xV hm ↦ by
    have hxL := mem_nestedRevenueStateLayer.mpr (mem_nestedRevenueStateVertices.mp xV.2)
    have hm₀ : (⟨xV.1.1.val - 1, by omega⟩ : Fin M).val + 1 < M := by dsimp; omega
    rw [Finset.sum_congr rfl fun u _ ↦ hdecF _ hm₀ u xV.1.2]; exact hin _ hm _ hxL
  refine ⟨w0, fun row ↦ ?_, fun j ↦ hx_bin j.1, ?_⟩
  · rcases row with (j | j) | ((xV | e | p | p) |
        (p | p | xV | xV | xV | xV | (u | u) | (u | p)) | (xV | xV | ⟨xV, j⟩)) |
        (xV | e | u | p | p | p | p | p | u)
    · rw [hinl.1 j]; have ⟨h0, _⟩ := Set.mem_Icc.mp (hx_bin j.1).mem_Icc
      dsimp [w0, paretoRowRHS]; linarith
    · rw [hinl.2 j]; have ⟨_, h1⟩ := Set.mem_Icc.mp (hx_bin j.1).mem_Icc
      dsimp [w0, paretoRowRHS]; linarith
    · rw [hpn.1 xV]; dsimp [w0, paretoRowRHS]; linarith [hg0 xV.1.1 xV.1.2]
    · rw [hpn.2.1 e]; dsimp [w0, paretoRowRHS]; linarith [hf0 e.1.1.1 e.1.1.2 e.1.2.2]
    · rw [hpn.2.2.1 p]; dsimp [w0, paretoRowRHS]; linarith [le_max_right (eps p.1.1 p.1.2) 0]
    · rw [hpn.2.2.2 p]; dsimp [w0, paretoRowRHS]; linarith [le_max_right (-eps p.1.1 p.1.2) 0]
    · rw [hfl.1 p, hdecG_fn, heps p]; dsimp [paretoRowRHS]
      linarith [hmarg p.1.1 p.1.2 (mem_activePastPairs.mp p.2)]
    · rw [hfl.2.1 p, hdecG_fn, heps p]; dsimp [paretoRowRHS]
      linarith [hmarg p.1.1 p.1.2 (mem_activePastPairs.mp p.2)]
    · rw [hfl.2.2.1 xV]; split_ifs with hm
      · rw [hout_sum xV hm]; dsimp [w0, paretoRowRHS]; linarith
      · exact le_rfl
    · rw [hfl.2.2.2.1 xV]; split_ifs with hm
      · rw [hout_sum xV hm]; dsimp [w0, paretoRowRHS]; linarith
      · exact le_rfl
    · rw [hfl.2.2.2.2.1 xV]; split_ifs with hm
      · rw [hin_sum xV hm]; dsimp [w0, paretoRowRHS]; linarith
      · exact le_rfl
    · rw [hfl.2.2.2.2.2.1 xV]; split_ifs with hm
      · rw [hin_sum xV hm]; dsimp [w0, paretoRowRHS]; linarith
      · exact le_rfl
    · cases u; rw [hfl.2.2.2.2.2.2.1, hdecG_fn]; dsimp [paretoRowRHS]; linarith [hlast]
    · cases u; rw [hfl.2.2.2.2.2.2.2.1, hdecG_fn]; dsimp [paretoRowRHS]; linarith [hlast]
    · cases u; rw [hfl.2.2.2.2.2.2.2.2.1]; cases normKind
      · rw [assortmentErrNorm_l1] at hnorm
        have hsum : (∑ p : PIdx past, (w0 (.inl (.inl (.inr (.inr (.inl p))))) +
            w0 (.inl (.inl (.inr (.inr (.inr p))))))) =
            ∑ p ∈ activePastPairs past, |eps p.1 p.2| := by
          rw [← Finset.sum_coe_sort (activePastPairs past)]
          exact Finset.sum_congr rfl fun p _ ↦ habs p
        rw [hsum]; exact hnorm
      · exact le_rfl
    · rw [hfl.2.2.2.2.2.2.2.2.2 p]; cases normKind
      · exact le_rfl
      · rw [assortmentErrNorm_lInf, dite_eq_left hActNe] at hnorm
        have hle := (Finset.le_sup' (fun q : Fin M × α ↦ |eps q.1 q.2|) p.2).trans hnorm
        rw [habs p]; exact hle
    · rw [hbl.1 xV]; dsimp [paretoRowRHS]; split_ifs with hc h0
      · have hb := hb1 xV.1 xV.2 hc.1 hc.2; dsimp [w0]; rw [h0, hx_i0] at hb; linarith
      · have hb := hb1 xV.1 xV.2 hc.1 hc.2; dsimp [w0]; linarith
      · exact le_rfl
    · rw [hbl.2.1 xV]; dsimp [paretoRowRHS]; split_ifs with hc h0
      · have hb := hb2 xV.1 xV.2 hc.1 hc.2; dsimp [w0]; rw [h0, hx_i0] at hb; linarith
      · have hb := hb2 xV.1 xV.2 hc.1 hc.2; dsimp [w0]; linarith
      · exact le_rfl
    · rw [hbl.2.2 xV j]; dsimp [paretoRowRHS]; split_ifs with hc h0
      · have hb := hb3 xV.1 xV.2 j hc.1 hc.2; dsimp [w0]; rw [h0, hx_i0] at hb; linarith
      · have hb := hb3 xV.1 xV.2 j hc.1 hc.2; dsimp [w0]; linarith
      · exact le_rfl
    · rw [hdu.1 xV]; have hv := hd.1 xV.1 xV.2
      have hpen := nestedBigMPenalty_eq_const_add_sumP r past rMax i0 hx_i0 xV.1
      dsimp [w0, paretoRowRHS]; linarith
    · rw [hdu.2.1 e]; exact hd.2.1 e.1 e.2
    · cases u; rw [hdu.2.2.1]; cases normKind
      · simpa [w0, paretoRowRHS] using hd.2.2.1
      · exact le_rfl
    · rw [hdu.2.2.2.1 p]; cases normKind
      · have := (hd.2.2.2 p.1.1 p.1.2 (mem_activePastPairs.mp p.2)).1
        dsimp [w0, paretoRowRHS]; linarith
      · exact le_rfl
    · rw [hdu.2.2.2.2.1 p]; cases normKind
      · have := (hd.2.2.2 p.1.1 p.1.2 (mem_activePastPairs.mp p.2)).2
        dsimp [w0, paretoRowRHS]; linarith
      · exact le_rfl
    · rw [hdu.2.2.2.2.2.1 p]; cases normKind
      · exact le_rfl
      · have := (hd.2.2 p.1.1 p.1.2 (mem_activePastPairs.mp p.2)).1
        dsimp [w0, paretoRowRHS]; linarith
    · rw [hdu.2.2.2.2.2.2.1 p]; cases normKind
      · exact le_rfl
      · have := (hd.2.2 p.1.1 p.1.2 (mem_activePastPairs.mp p.2)).2.1
        dsimp [w0, paretoRowRHS]; linarith
    · rw [hdu.2.2.2.2.2.2.2.1 p]; cases normKind
      · exact le_rfl
      · have := (hd.2.2 p.1.1 p.1.2 (mem_activePastPairs.mp p.2)).2.2
        dsimp [w0, paretoRowRHS]; linarith
    · cases u; rw [hdu.2.2.2.2.2.2.2.2]
      have hobj_eq := pareto_dualObj_eq past v normKind eta αv μ z ζ
      dsimp [w0, paretoRowRHS] at *; linarith
  · rw [paretoCost_dotProduct, hdecG_fn]

private theorem paretoMilp_decode {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ} [NeZero M]
    (r : α → ℝ) (past : Fin M → Finset α) (v : Fin M → α → ℝ) (normKind : ErrNormKind)
    (eta theta rMax : ℝ) (i0 : α) (hActNe : (activePastPairs past).Nonempty)
    (w0 : ParetoContIdx r past ⊕ {i : α // i ≠ i0} → ℝ)
    (hA0 : paretoMilpMatrix r past v normKind eta rMax i0 *ᵥ w0 ≤
      paretoRowRHS r past v normKind eta theta rMax i0)
    (hw_bin : ∀ j, IsBinary (w0 (.inr j))) :
    ∃ x g f eps αv β γ μ z ζ,
      IsNestedParetoMILPFeasible r past i0 v normKind eta theta rMax x g f eps αv β γ μ z ζ ∧
      paretoCost r past i0 ⬝ᵥ w0 = nestedCompactLPObj r past g := by
  classical
  let x : α → ℝ := fun i ↦ if h : i = i0 then 1 else w0 (.inr ⟨i, h⟩)
  let g := decG r past w0
  let f := decF r past w0
  let eps : Fin M → α → ℝ := fun m i ↦
    if h : (m, i) ∈ activePastPairs past then
      w0 (.inl (.inl (.inr (.inr (.inl ⟨(m, i), h⟩))))) -
        w0 (.inl (.inl (.inr (.inr (.inr ⟨(m, i), h⟩)))))
    else 0
  let αv : Fin M → α → ℝ := fun m i ↦
    if h : (m, i) ∈ activePastPairs past then w0 (.inl (.inr (.inl ⟨(m, i), h⟩))) else 0
  let β : Fin M × α × ℝ → ℝ := fun xV ↦
    if h : xV ∈ nestedRevenueStateVertices r past then
      w0 (.inl (.inr (.inr (.inl ⟨xV, h⟩)))) else 0
  let γ : Fin M × α × ℝ → ℝ := fun xV ↦
    if h : xV ∈ nestedRevenueStateVertices r past then
      w0 (.inl (.inr (.inr (.inr (.inl ⟨xV, h⟩))))) else 0
  let μ : ℝ := w0 (.inl (.inr (.inr (.inr (.inr (.inl (.inl .unit)))))))
  let z : ℝ := w0 (.inl (.inr (.inr (.inr (.inr (.inl (.inr .unit)))))))
  let ζ : Fin M → α → ℝ := fun m i ↦
    if h : (m, i) ∈ activePastPairs past then
      w0 (.inl (.inr (.inr (.inr (.inr (.inr ⟨(m, i), h⟩)))))) else 0
  have hx_bin : IsBinaryVec x := fun i ↦ by
    dsimp [x]; split_ifs with h
    · exact isBinary_one
    · exact hw_bin ⟨i, h⟩
  have hx_i0 : x i0 = 1 := by simp [x]
  have hpn := paretoMilpMatrix_mulVec_primalNonneg r past v normKind eta rMax i0 w0
  have hfl := paretoMilpMatrix_mulVec_flow r past v normKind eta rMax i0 w0
  have hbl := paretoMilpMatrix_mulVec_blocked r past v normKind eta rMax i0 w0
  have hdu := paretoMilpMatrix_mulVec_dual r past v normKind eta rMax i0 w0
  have hg0 : ∀ m u, 0 ≤ g m u := fun m u ↦ by
    dsimp [g, decG]; split_ifs with hv
    · have hle := hA0 (.inr (.inl (.inl (.inl ⟨(m, u), hv⟩)))); rw [hpn.1] at hle
      dsimp [paretoRowRHS] at hle; linarith
    · exact le_rfl
  have hf0 : ∀ m u y, 0 ≤ f m u y := fun m u y ↦ by
    dsimp [f, decF]; split_ifs with he
    · have hle := hA0 (.inr (.inl (.inl (.inr (.inl ⟨((m, u), (⟨m.val + 1, he.1⟩, y)), he.2⟩)))))
      rw [hpn.2.1] at hle; dsimp [paretoRowRHS] at hle; linarith
    · exact le_rfl
  have hep0 : ∀ p : PIdx past, 0 ≤ w0 (.inl (.inl (.inr (.inr (.inl p))))) := fun p ↦ by
    have hle := hA0 (.inr (.inl (.inl (.inr (.inr (.inl p))))))
    rw [hpn.2.2.1] at hle; dsimp [paretoRowRHS] at hle; linarith
  have hem0 : ∀ p : PIdx past, 0 ≤ w0 (.inl (.inl (.inr (.inr (.inr p))))) := fun p ↦ by
    have hle := hA0 (.inr (.inl (.inl (.inr (.inr (.inr p))))))
    rw [hpn.2.2.2] at hle; dsimp [paretoRowRHS] at hle; linarith
  have hg_eval : ∀ (xV : VIdx r past), g xV.1.1 xV.1.2 = w0 (.inl (.inl (.inl xV))) :=
    fun xV ↦ dite_eq_left xV.2
  have heps_eval : ∀ (p : PIdx past), eps p.1.1 p.1.2 =
      w0 (.inl (.inl (.inr (.inr (.inl p))))) - w0 (.inl (.inl (.inr (.inr (.inr p))))) :=
    fun p ↦ dite_eq_left p.2
  have hrel : IsNestedRelaxedFlowFeasible r past v normKind eta g f eps := by
    rw [isNestedRelaxedFlowFeasible_iff]
    refine ⟨hg0, hf0, fun m u hv ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hv,
      fun m hm u y he ↦ decF_supp r past w0 m hm u y he, fun m i hi ↦ ?_,
      fun m hm u hu ↦ ?_, fun m hm y hy ↦ ?_, ?_, ?_⟩
    · let p : PIdx past := ⟨(m, i), mem_activePastPairs.mpr hi⟩
      have h1 := hA0 (.inr (.inl (.inr (.inl (.inl p)))))
      have h2 := hA0 (.inr (.inl (.inr (.inl (.inr (.inl p))))))
      rw [hfl.1] at h1; rw [hfl.2.1] at h2
      dsimp [paretoRowRHS] at h1 h2; dsimp only [g] at *; rw [heps_eval p]; linarith
    · let xV : VIdx r past := ⟨(m, u), mem_nestedRevenueStateVertices.mpr
        (mem_nestedRevenueStateLayer.mp hu)⟩
      have h1 := hA0 (.inr (.inl (.inr (.inl (.inr (.inr (.inl xV)))))))
      have h2 := hA0 (.inr (.inl (.inr (.inl (.inr (.inr (.inr (.inl xV))))))))
      rw [hfl.2.2.1, dite_eq_left hm] at h1; rw [hfl.2.2.2.1, dite_eq_left hm] at h2
      dsimp [paretoRowRHS] at h1 h2; dsimp only [f] at *; rw [hg_eval xV]; linarith
    · let xV : VIdx r past := ⟨(m, y), mem_nestedRevenueStateVertices.mpr
        (mem_nestedRevenueStateLayer.mp hy)⟩
      have h1 := hA0 (.inr (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inl xV)))))))))
      have h2 := hA0 (.inr (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl xV))))))))))
      rw [hfl.2.2.2.2.1, dite_eq_left hm] at h1; rw [hfl.2.2.2.2.2.1, dite_eq_left hm] at h2
      dsimp [paretoRowRHS] at h1 h2; dsimp only [f] at *; rw [hg_eval xV]; linarith
    · have h1 := hA0 (.inr (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr
          (.inl (.inl .unit))))))))))))
      have h2 := hA0 (.inr (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr
          (.inl (.inr .unit))))))))))))
      rw [hfl.2.2.2.2.2.2.1] at h1; rw [hfl.2.2.2.2.2.2.2.1] at h2
      dsimp [paretoRowRHS] at h1 h2; dsimp only [g] at *; linarith
    · cases normKind
      · rw [assortmentErrNorm_l1, ← Finset.sum_coe_sort (activePastPairs past)]
        have h1 := hA0 (.inr (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr
            (.inr (.inl .unit))))))))))))
        rw [hfl.2.2.2.2.2.2.2.2.1] at h1; dsimp [paretoRowRHS] at h1
        refine (Finset.sum_le_sum fun p _ ↦ ?_).trans h1
        rw [heps_eval p, abs_le]; exact ⟨by linarith [hep0 p, hem0 p], by linarith [hep0 p, hem0 p]⟩
      · rw [assortmentErrNorm_lInf, dite_eq_left hActNe]
        refine Finset.sup'_le hActNe _ fun q hq ↦ ?_
        let p : PIdx past := ⟨q, hq⟩
        have h1 := hA0 (.inr (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr
            (.inr (.inr p))))))))))))
        rw [hfl.2.2.2.2.2.2.2.2.2] at h1; dsimp [paretoRowRHS] at h1
        rw [heps_eval p, abs_le]; exact ⟨by linarith [hep0 p, hem0 p], by linarith [hep0 p, hem0 p]⟩
  have hlin : IsNestedLinearBlockedBounds r past x g := by
    rw [isNestedLinearBlockedBounds_iff]
    refine ⟨fun xv hxv hc1 hc2 ↦ ?_, fun xv hxv hc1 hc2 ↦ ?_, fun xv hxv j hj1 hj2 ↦ ?_⟩
    · have hle := hA0 (.inr (.inl (.inr (.inr (.inl ⟨xv, hxv⟩)))))
      rw [hbl.1, ite_eq_left ⟨hc1, hc2⟩] at hle; have hg_eq := hg_eval ⟨xv, hxv⟩
      dsimp [paretoRowRHS] at hle; rw [ite_eq_left ⟨hc1, hc2⟩] at hle
      dsimp [x] at *; split_ifs at hle ⊢ <;> linarith
    · have hle := hA0 (.inr (.inl (.inr (.inr (.inr (.inl ⟨xv, hxv⟩))))))
      rw [hbl.2.1, ite_eq_left ⟨hc1, hc2⟩] at hle; have hg_eq := hg_eval ⟨xv, hxv⟩
      dsimp [paretoRowRHS] at hle; rw [ite_eq_left ⟨hc1, hc2⟩] at hle
      dsimp [x] at *; split_ifs at hle ⊢ <;> linarith
    · have hle := hA0 (.inr (.inl (.inr (.inr (.inr (.inr (⟨xv, hxv⟩, j)))))))
      rw [hbl.2.2, ite_eq_left ⟨hj1, hj2⟩] at hle; have hg_eq := hg_eval ⟨xv, hxv⟩
      dsimp [paretoRowRHS] at hle; rw [ite_eq_left ⟨hj1, hj2⟩] at hle
      dsimp [x] at *; split_ifs at hle ⊢ <;> linarith
  have hd : IsPenalizedFlowDualFeasible r past normKind (nestedBigMPenalty r past rMax x)
      αv β γ μ z ζ := by
    rw [isPenalizedFlowDualFeasible_iff]
    refine ⟨fun xv hxv ↦ ?_, fun e he ↦ ?_, ?_⟩
    · have hle := hA0 (.inr (.inr (.inl ⟨xv, hxv⟩))); rw [hdu.1] at hle
      have hpen := nestedBigMPenalty_eq_const_add_sumP r past rMax i0 hx_i0 xv
      have hsum_x : (∑ j : {i : α // i ≠ i0}, penaltyCoeffP r past rMax xv j.1 * x j.1) =
          ∑ j : {i : α // i ≠ i0}, penaltyCoeffP r past rMax xv j.1 * w0 (.inr j) :=
        Finset.sum_congr rfl fun j _ ↦ by simp [x, j.2]
      have hα_eq : αv xv.1 xv.2.1 = w0 (.inl (.inr (.inl ⟨(xv.1, xv.2.1),
          mem_activePastPairs.mpr (mem_nestedRevenueStateVertices.mp hxv).1⟩))) :=
        dite_eq_left (mem_activePastPairs.mpr (mem_nestedRevenueStateVertices.mp hxv).1)
      have hβ_eq : (if xv.1.val + 1 < M then β xv else 0) =
          if xv.1.val + 1 < M then w0 (.inl (.inr (.inr (.inl ⟨xv, hxv⟩)))) else 0 := by
        split_ifs <;> [exact dite_eq_left hxv; rfl]
      have hγ_eq : (if 0 < xv.1.val then γ xv else 0) =
          if 0 < xv.1.val then w0 (.inl (.inr (.inr (.inr (.inl ⟨xv, hxv⟩))))) else 0 := by
        split_ifs <;> [exact dite_eq_left hxv; rfl]
      rw [hα_eq, hβ_eq, hγ_eq, hpen, hsum_x]; dsimp [paretoRowRHS, μ] at hle ⊢; linarith
    · have hle := hA0 (.inr (.inr (.inr (.inl ⟨e, he⟩))))
      rw [hdu.2.1] at hle; have he' := mem_nestedRevenueStateEdges.mp he
      have hβ_eq : β e.1 = w0 (.inl (.inr (.inr (.inl ⟨e.1, he'.1⟩)))) := dite_eq_left he'.1
      have hγ_eq : γ e.2 = w0 (.inl (.inr (.inr (.inr (.inl ⟨e.2, he'.2.1⟩))))) :=
        dite_eq_left he'.2.1
      rw [hβ_eq, hγ_eq]; simpa [paretoRowRHS] using hle
    · cases normKind
      · refine ⟨?_, fun m i hi ↦ ⟨?_, ?_⟩⟩
        · have hle := hA0 (.inr (.inr (.inr (.inr (.inl .unit)))))
          rw [hdu.2.2.1] at hle; dsimp [paretoRowRHS, z] at hle ⊢; linarith
        · let p : PIdx past := ⟨(m, i), mem_activePastPairs.mpr hi⟩
          have hle := hA0 (.inr (.inr (.inr (.inr (.inr (.inl p))))))
          rw [hdu.2.2.2.1] at hle; have hα : αv m i = w0 (.inl (.inr (.inl p))) := dite_eq_left p.2
          dsimp [paretoRowRHS, z] at hle ⊢; linarith
        · let p : PIdx past := ⟨(m, i), mem_activePastPairs.mpr hi⟩
          have hle := hA0 (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))
          rw [hdu.2.2.2.2.1] at hle
          have hα : αv m i = w0 (.inl (.inr (.inl p))) := dite_eq_left p.2
          dsimp [paretoRowRHS, z] at hle ⊢; linarith
      · intro m i hi
        let p : PIdx past := ⟨(m, i), mem_activePastPairs.mpr hi⟩
        have h1 := hA0 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))))
        have h2 := hA0 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))))
        have h3 := hA0 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))))))
        rw [hdu.2.2.2.2.2.1] at h1; rw [hdu.2.2.2.2.2.2.1] at h2; rw [hdu.2.2.2.2.2.2.2.1] at h3
        have hα : αv m i = w0 (.inl (.inr (.inl p))) := dite_eq_left p.2
        have hζ : ζ m i = w0 (.inl (.inr (.inr (.inr (.inr (.inr p)))))) := dite_eq_left p.2
        dsimp [paretoRowRHS] at h1 h2 h3; exact ⟨by linarith, by linarith, by linarith⟩
  have htheta' : theta ≤ penalizedFlowDualObj past v normKind eta αv μ z ζ := by
    have hle := hA0 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr .unit))))))))))
    rw [hdu.2.2.2.2.2.2.2.2] at hle; dsimp [paretoRowRHS] at hle
    have hα_sum : (∑ p : PIdx past, v p.1.1 p.1.2 * w0 (.inl (.inr (.inl p)))) =
        ∑ p : PIdx past, v p.1.1 p.1.2 * αv p.1.1 p.1.2 :=
      Finset.sum_congr rfl fun p _ ↦ by dsimp [αv]; rw [dite_eq_left p.2]
    rw [← pareto_dualObj_eq past v normKind eta αv μ z ζ]
    rw [← Finset.univ_eq_attach] at hle
    cases normKind
    · dsimp only [μ, z] at hle ⊢; rw [hα_sum] at hle; linarith
    · have hζ_sum : (∑ p : PIdx past, w0 (.inl (.inr (.inr (.inr (.inr (.inr p))))))) =
          ∑ p : PIdx past, ζ p.1.1 p.1.2 :=
        Finset.sum_congr rfl fun p _ ↦ by dsimp [ζ]; rw [dite_eq_left p.2]
      dsimp only [μ] at hle ⊢; rw [hα_sum, hζ_sum] at hle; linarith
  exact ⟨x, g, f, eps, αv, β, γ, μ, z, ζ, ⟨hx_bin, hx_i0, hrel, hlin, hd, htheta'⟩,
    paretoCost_dotProduct r past i0 w0⟩

/-- **Polynomial-Size Matrix MILP Reformulation (`thm:nested_reform_pareto`)**: for any nested
past assortment family on `n + 1` products (`|α| = n + 1`) and feasible threshold
`theta ≤ maxRobustAssortmentValue`, there exists an explicit finite-dimensional
`MixedBinaryLinearForm n nCont nCons` with `n` binary variables,
`nCont ≤ M * (n + 1)^4 + 3 * M * (n + 1)^2 + 4 * M * (n + 1) + 2` continuous variables, and
`nCons ≤ 2 * M * (n + 1)^4 + M * (n + 1)^3 + 8 * M * (n + 1)^2 + 10 * M * (n + 1) + 2 * n + 5`
linear inequality constraints whose feasible set is nonempty and whose attained supremum equals
`paretoBestCaseValue`. -/
theorem exists_mixedBinaryLinearForm_paretoBestCaseValue {α : Type*} [Fintype α] [LinearOrder α]
    {n M : ℕ} [NeZero M] (hcard : Fintype.card α = n + 1) {r : α → ℝ}
    (hr_inj : Function.Injective r) (hr_nonneg : ∀ j, 0 ≤ r j) {rMax : ℝ}
    (hr_le : ∀ j, r j ≤ rMax) {past : Fin M → Finset α} (hnest : IsNestedAssortmentFamily past)
    {i0 : α} (hpast0 : i0 ∈ past ⟨0, NeZero.pos M⟩)
    (hpast_univ : past ⟨M - 1, Nat.sub_lt (NeZero.pos M) zero_lt_one⟩ = Finset.univ)
    {v : Fin M → α → ℝ} {normKind : ErrNormKind} {eta theta : ℝ}
    (hU : (rankingAmbiguitySet past v normKind eta).Nonempty)
    (htheta : theta ≤ maxRobustAssortmentValue r past v normKind eta (assortmentsContaining i0)) :
    ∃ (nCont nCons : ℕ) (F : MixedBinaryLinearForm n nCont nCons),
      nCont ≤ M * (n + 1) ^ 4 + 3 * M * (n + 1) ^ 2 + 4 * M * (n + 1) + 2 ∧
      nCons ≤ 2 * M * (n + 1) ^ 4 + M * (n + 1) ^ 3 + 8 * M * (n + 1) ^ 2 +
        10 * M * (n + 1) + 2 * n + 5 ∧
      F.feasibleSet.Nonempty ∧
      (∃ w ∈ F.feasibleSet,
        F.c ⬝ᵥ w = paretoBestCaseValue r past v normKind eta theta (assortmentsContaining i0)) ∧
      sSup ((F.c ⬝ᵥ ·) '' F.feasibleSet) =
        paretoBestCaseValue r past v normKind eta theta (assortmentsContaining i0) := by
  classical
  have hBinCard : Fintype.card {i : α // i ≠ i0} = n := by
    have h1 := Fintype.card_subtype_compl (fun i : α ↦ i = i0)
    rw [Fintype.card_subtype_eq i0, hcard] at h1
    calc
      Fintype.card {i : α // i ≠ i0} = Fintype.card {i : α // ¬ i = i0} :=
        Fintype.card_congr (Equiv.refl _)
      _ = n := by omega
  let eBin : {i : α // i ≠ i0} ≃ Fin n := Fintype.equivFinOfCardEq hBinCard
  let nCont := Fintype.card (ParetoContIdx r past)
  let nCons := Fintype.card (ParetoRowIdx r past i0)
  let eCont := Fintype.equivFin (ParetoContIdx r past)
  let eRow := Fintype.equivFin (ParetoRowIdx r past i0)
  let A0 := paretoMilpMatrix r past v normKind eta rMax i0
  let b0 := paretoRowRHS r past v normKind eta theta rMax i0
  let c0 := paretoCost r past i0
  let eCol : Fin nCont ⊕ Fin n ≃ ParetoContIdx r past ⊕ {i : α // i ≠ i0} :=
    Equiv.sumCongr eCont.symm eBin.symm
  let F : MixedBinaryLinearForm n nCont nCons :=
    { A := A0.submatrix eRow.symm eCol
      b := b0 ∘ eRow.symm
      c := c0 ∘ eCol }
  have hContBound :
      nCont ≤ M * (n + 1) ^ 4 + 3 * M * (n + 1) ^ 2 + 4 * M * (n + 1) + 2 := by
    have hP := card_activePastPairs_le' past
    have hV := card_nestedRevenueStateVertices_le r past
    have hE := card_nestedRevenueStateEdges_le r past
    rw [hcard] at hP hV hE; dsimp [nCont, ParetoContIdx]
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_unique]; linarith
  have hConsBound :
      nCons ≤ 2 * M * (n + 1) ^ 4 + M * (n + 1) ^ 3 + 8 * M * (n + 1) ^ 2 +
        10 * M * (n + 1) + 2 * n + 5 := by
    have hP := card_activePastPairs_le' past
    have hV := card_nestedRevenueStateVertices_le r past
    have hE := card_nestedRevenueStateEdges_le r past
    have hVA : (nestedRevenueStateVertices r past).card * Fintype.card α ≤ M * (n + 1) ^ 3 := by
      rw [hcard] at hV ⊢; nlinarith
    rw [hcard] at hP hV hE; dsimp [nCons, ParetoRowIdx]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_unique,
      hBinCard]; linarith
  have hActNe : (activePastPairs past).Nonempty :=
    ⟨(⟨0, NeZero.pos M⟩, i0), mem_activePastPairs.mpr hpast0⟩
  obtain ⟨xStar, gStar, fStar, epsStar, αvStar, βStar, γStar, μStar, zStar, ζStar,
      hfeasStar, hobjStar⟩ :=
    exists_isNestedParetoMILPFeasible_eq_paretoBestCaseValue hr_inj hr_nonneg hr_le hnest
      hpast0 hpast_univ hU htheta
  obtain ⟨w0Star, hw0Star_A, hw0Star_bin, hw0Star_c⟩ :=
    paretoMilp_encode r past v normKind eta theta rMax i0 hActNe hfeasStar
  let wStar : Fin nCont ⊕ Fin n → ℝ := w0Star ∘ eCol
  have hwStar_mem : wStar ∈ F.feasibleSet := by
    refine ⟨fun rowIdx ↦ ?_, fun j ↦ ?_⟩
    · have hrow_eq : (F.A *ᵥ wStar) rowIdx = (A0 *ᵥ w0Star) (eRow.symm rowIdx) := by
        simp only [F, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
        exact Equiv.sum_comp eCol fun c ↦ A0 (eRow.symm rowIdx) c * w0Star c
      rw [hrow_eq]; exact hw0Star_A (eRow.symm rowIdx)
    · dsimp [wStar, eCol]; exact hw0Star_bin (eBin.symm j)
  have hwStar_obj : F.c ⬝ᵥ wStar =
      paretoBestCaseValue r past v normKind eta theta (assortmentsContaining i0) := by
    have hdot : F.c ⬝ᵥ wStar = c0 ⬝ᵥ w0Star := by
      simp only [F, dotProduct]; exact Equiv.sum_comp eCol fun c ↦ c0 c * w0Star c
    rw [hdot, hw0Star_c, hobjStar]
  have hGreatest : IsGreatest ((F.c ⬝ᵥ ·) '' F.feasibleSet)
      (paretoBestCaseValue r past v normKind eta theta (assortmentsContaining i0)) := by
    refine ⟨⟨wStar, hwStar_mem, hwStar_obj⟩, ?_⟩
    rintro _ ⟨w, ⟨hAw, hw_bin⟩, rfl⟩
    let w0 : ParetoContIdx r past ⊕ {i : α // i ≠ i0} → ℝ := w ∘ eCol.symm
    have hw0_A : A0 *ᵥ w0 ≤ b0 := fun row ↦ by
      have hle := hAw (eRow row)
      have hrow_eq : (F.A *ᵥ w) (eRow row) = (A0 *ᵥ w0) row := by
        calc
          (F.A *ᵥ w) (eRow row) = ∑ c, A0 row (eCol c) * w c := by
            simp only [F, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.symm_apply_apply]
          _ = ∑ c, A0 row (eCol c) * w0 (eCol c) :=
            Finset.sum_congr rfl fun c _ ↦ by dsimp [w0]; rw [Equiv.symm_apply_apply]
          _ = (A0 *ᵥ w0) row := Equiv.sum_comp eCol fun c ↦ A0 row c * w0 c
      rw [hrow_eq] at hle; simpa [F] using hle
    have hw0_bin : ∀ j, IsBinary (w0 (.inr j)) := fun j ↦ by
      have hbin := hw_bin (eBin j); simpa [w0, eCol] using hbin
    obtain ⟨x, g, f, eps, αv, β, γ, μ, z, ζ, hfeas, hobj⟩ :=
      paretoMilp_decode r past v normKind eta theta rMax i0 hActNe w0 hw0_A hw0_bin
    have hdot : F.c ⬝ᵥ w = c0 ⬝ᵥ w0 := by
      calc
        F.c ⬝ᵥ w = ∑ c, c0 (eCol c) * w c := by simp only [F, dotProduct]; rfl
        _ = ∑ c, c0 (eCol c) * w0 (eCol c) :=
          Finset.sum_congr rfl fun c _ ↦ by dsimp [w0]; rw [Equiv.symm_apply_apply]
        _ = c0 ⬝ᵥ w0 := Equiv.sum_comp eCol fun c ↦ c0 c * w0 c
    dsimp only; rw [hdot, hobj]
    exact isNestedParetoMILPFeasible_le_paretoBestCaseValue hr_inj hnest
      hpast0 hpast_univ hU hfeas
  exact ⟨nCont, nCons, F, hContBound, hConsBound, ⟨wStar, hwStar_mem⟩,
    ⟨wStar, hwStar_mem, hwStar_obj⟩, hGreatest.csSup_eq⟩

end PolySizeParetoMILP

/-! ### 2. Positive and Negative `Fin 2` Witness -/

section Witnesses

/-- Positive and negative `Fin 2` witness for `exists_mixedBinaryLinearForm_paretoBestCaseValue`:
on `r = ![0, 1]`, `past = ![{0}, {0, 1}]`, uniform `lam₀` (`v = ![1, 0]` at stage `0`,
`![1/2, 1/2]` at stage `1`), threshold `θ = 1 / 2` yields a nonempty polynomial-size
`MixedBinaryLinearForm` attaining `paretoBestCaseValue`, while `θ = 2` lies strictly above
`maxRobustAssortmentValue`. -/
theorem nestedParetoMatrix_fin2_witness :
    let r : Fin 2 → ℝ := ![0, 1]
    let past : Fin 2 → Finset (Fin 2) := ![{0}, {0, 1}]
    let lam₀ : Equiv.Perm (Fin 2) → ℝ := fun _ ↦ 1 / 2
    let v : Fin 2 → Fin 2 → ℝ := fun m i ↦ rankingChoiceProb lam₀ (past m) i
    (∃ (nCont nCons : ℕ) (F : MixedBinaryLinearForm 1 nCont nCons),
      nCont ≤ 2 * (1 + 1) ^ 4 + 3 * 2 * (1 + 1) ^ 2 + 4 * 2 * (1 + 1) + 2 ∧
      nCons ≤ 2 * 2 * (1 + 1) ^ 4 + 2 * (1 + 1) ^ 3 + 8 * 2 * (1 + 1) ^ 2 +
        10 * 2 * (1 + 1) + 2 * 1 + 5 ∧
      F.feasibleSet.Nonempty ∧
      (∃ w ∈ F.feasibleSet,
        F.c ⬝ᵥ w = paretoBestCaseValue r past v .l1 0 (1 / 2) (assortmentsContaining 0)) ∧
      sSup ((F.c ⬝ᵥ ·) '' F.feasibleSet) =
        paretoBestCaseValue r past v .l1 0 (1 / 2) (assortmentsContaining 0)) ∧
    ¬ ((2 : ℝ) ≤ maxRobustAssortmentValue r past v .l1 0 (assortmentsContaining 0)) := by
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
  have hneg : ¬ ((2 : ℝ) ≤ maxRobustAssortmentValue r past v .l1 0 (assortmentsContaining 0)) := by
    intro hle
    have h := (exists_isNestedParetoMILPFeasible_iff hr_inj hr_nonneg hr_le hnest hpast0
      hpast_univ hU).mpr
      ((paretoFeasibleSet_nonempty_iff (assortmentsContaining_nonempty 0)).mpr hle)
    exact nestedParetoMILP_fin2_witness.2.2 h
  exact ⟨exists_mixedBinaryLinearForm_paretoBestCaseValue (by decide) hr_inj hr_nonneg hr_le
      hnest hpast0 hpast_univ hU htheta_ok, hneg⟩

end Witnesses

end Optimization

