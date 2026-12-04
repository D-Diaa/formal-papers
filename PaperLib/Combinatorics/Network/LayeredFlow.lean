/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Layered Flows and Path Decomposition

A *layered flow* of depth `k` on a finite vertex type `α` is a step-indexed nonnegative real
edge-weight function `w : Fin k → α → α → ℝ` satisfying flow conservation at every intermediate
layer: for each step `j : Fin k` with `j.val + 1 < k` and every vertex `v : α`, the total incoming
weight `∑ u, w j u v` equals the total outgoing weight `∑ x, w ⟨j.val + 1, hj⟩ v x`.

Every layered flow of positive depth has constant total weight across all layers and decomposes as
a finite positively weighted sum of full-length directed paths supported on the positive edges of
`w`, with the path weights summing to the total flow value. As a consequence, any step-indexed
edge-length function admits a positive-support path whose length is at most the flow-weighted
average length.

## Main declarations

* `Combinatorics.Network.IsLayeredFlow`, `Combinatorics.Network.isLayeredFlow_def`,
  `Combinatorics.Network.isLayeredFlow_iff`, `Combinatorics.Network.IsLayeredFlow.nonneg`,
  `Combinatorics.Network.IsLayeredFlow.balance`, `Combinatorics.Network.isLayeredFlow_zero`:
  the layered flow predicate and its basic API.
* `Combinatorics.Network.layeredFlowTotal`, `Combinatorics.Network.layeredFlowTotal_def`,
  `Combinatorics.Network.IsLayeredFlow.layeredFlowTotal_eq`,
  `Combinatorics.Network.IsLayeredFlow.layeredFlowTotal_nonneg`,
  `Combinatorics.Network.IsLayeredFlow.eq_zero_of_layeredFlowTotal_eq_zero`:
  layer totals, layer invariance, nonnegativity, and vanishing characterization.
* `Combinatorics.Network.IsLayeredFlow.exists_pos_path`: existence of a positive-support path when
  the total flow is strictly positive.
* `Combinatorics.Network.IsLayeredFlow.exists_path_decomposition`: exact finite path decomposition
  of any layered flow of positive depth into positively weighted positive-support paths.
* `Combinatorics.Network.sum_mul_pathLength_eq_sum_mul_weight`,
  `Combinatorics.Network.IsLayeredFlow.exists_pos_path_length_le`,
  `Combinatorics.Network.IsLayeredFlow.exists_pos_path_length_le_of_total_eq_one`:
  weighted path-length identity and averaging corollaries.
* `Combinatorics.Network.exists_nontrivial_isLayeredFlow`,
  `Combinatorics.Network.exists_not_isLayeredFlow_balance`,
  `Combinatorics.Network.exists_not_isLayeredFlow_nonneg`:
  nontrivial positive and negative witnesses on `Fin 2`.
-/

@[expose] public section

namespace Combinatorics.Network

open Finset

/-! ### Layered flows and total flow value -/

section Defs

variable {α : Type*} [Fintype α] {k : ℕ}

/-- A step-indexed edge-weight function `w : Fin k → α → α → ℝ` is a *layered flow* if every edge
weight is nonnegative and, at every intermediate layer, the total incoming weight at each vertex
equals its total outgoing weight. -/
def IsLayeredFlow (w : Fin k → α → α → ℝ) : Prop :=
  (∀ (j : Fin k) (u v : α), 0 ≤ w j u v) ∧
    ∀ (j : Fin k) (hj : j.val + 1 < k) (v : α),
      ∑ u : α, w j u v = ∑ x : α, w ⟨j.val + 1, hj⟩ v x

/-- Definitional unfolding of `IsLayeredFlow`. -/
theorem isLayeredFlow_def (w : Fin k → α → α → ℝ) :
    IsLayeredFlow w ↔
      (∀ (j : Fin k) (u v : α), 0 ≤ w j u v) ∧
        ∀ (j : Fin k) (hj : j.val + 1 < k) (v : α),
          ∑ u : α, w j u v = ∑ x : α, w ⟨j.val + 1, hj⟩ v x :=
  Iff.rfl

/-- Characterization of `IsLayeredFlow` by nonnegativity and intermediate-layer conservation. -/
@[simp, grind =]
theorem isLayeredFlow_iff (w : Fin k → α → α → ℝ) :
    IsLayeredFlow w ↔
      (∀ (j : Fin k) (u v : α), 0 ≤ w j u v) ∧
        ∀ (j : Fin k) (hj : j.val + 1 < k) (v : α),
          ∑ u : α, w j u v = ∑ x : α, w ⟨j.val + 1, hj⟩ v x :=
  Iff.rfl

/-- Nonnegativity of edge weights in a layered flow. -/
theorem IsLayeredFlow.nonneg {w : Fin k → α → α → ℝ} (hw : IsLayeredFlow w)
    (j : Fin k) (u v : α) : 0 ≤ w j u v :=
  hw.1 j u v

/-- Intermediate-layer flow conservation at vertex `v` between steps `j` and `j + 1`. -/
theorem IsLayeredFlow.balance {w : Fin k → α → α → ℝ} (hw : IsLayeredFlow w)
    (j : Fin k) (hj : j.val + 1 < k) (v : α) :
    ∑ u : α, w j u v = ∑ x : α, w ⟨j.val + 1, hj⟩ v x :=
  hw.2 j hj v

/-- The identically zero edge-weight function is a layered flow. -/
theorem isLayeredFlow_zero :
    IsLayeredFlow (fun (_ : Fin k) (_ _ : α) ↦ (0 : ℝ)) :=
  ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ by simp⟩

/-- The total flow weight carried across layer `j`. -/
def layeredFlowTotal (w : Fin k → α → α → ℝ) (j : Fin k) : ℝ :=
  ∑ u : α, ∑ v : α, w j u v

/-- Definitional equation for `layeredFlowTotal`. -/
theorem layeredFlowTotal_def (w : Fin k → α → α → ℝ) (j : Fin k) :
    layeredFlowTotal w j = ∑ u : α, ∑ v : α, w j u v :=
  rfl

/-- The zero edge-weight function has zero total flow on every layer. -/
@[simp, grind =]
theorem layeredFlowTotal_zero (j : Fin k) :
    layeredFlowTotal (fun (_ : Fin k) (_ _ : α) ↦ (0 : ℝ)) j = 0 := by
  simp [layeredFlowTotal]

/-- A layered flow has nonnegative total weight on every layer. -/
theorem IsLayeredFlow.layeredFlowTotal_nonneg {w : Fin k → α → α → ℝ}
    (hw : IsLayeredFlow w) (j : Fin k) : 0 ≤ layeredFlowTotal w j :=
  sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ hw.nonneg j u v

/-- Adjacent layers of a layered flow carry equal total flow. -/
private theorem IsLayeredFlow.layeredFlowTotal_succ {w : Fin k → α → α → ℝ}
    (hw : IsLayeredFlow w) (j : Fin k) (hj : j.val + 1 < k) :
    layeredFlowTotal w j = layeredFlowTotal w ⟨j.val + 1, hj⟩ := by
  rw [layeredFlowTotal_def, layeredFlowTotal_def, sum_comm]
  exact sum_congr rfl fun v _ ↦ hw.balance j hj v

/-- Every layer of a layered flow carries the same total flow as layer `0`. -/
private theorem IsLayeredFlow.layeredFlowTotal_eq_zero_layer {w : Fin k → α → α → ℝ}
    (hw : IsLayeredFlow w) (hk : 0 < k) :
    ∀ (n : ℕ) (hn : n < k), layeredFlowTotal w ⟨n, hn⟩ = layeredFlowTotal w ⟨0, hk⟩
  | 0, _ => rfl
  | n + 1, hn => by
    have hn' : n < k := Nat.lt_of_succ_lt hn
    rw [← hw.layeredFlowTotal_succ ⟨n, hn'⟩ hn]
    exact hw.layeredFlowTotal_eq_zero_layer hk n hn'

/-- In a layered flow, the total flow is independent of the layer index. -/
theorem IsLayeredFlow.layeredFlowTotal_eq {w : Fin k → α → α → ℝ}
    (hw : IsLayeredFlow w) (j₁ j₂ : Fin k) :
    layeredFlowTotal w j₁ = layeredFlowTotal w j₂ := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.isLt
  rw [hw.layeredFlowTotal_eq_zero_layer hk j₁.val j₁.isLt,
    hw.layeredFlowTotal_eq_zero_layer hk j₂.val j₂.isLt]

/-- If a layered flow has zero total weight on some layer `j₀`, then every edge weight vanishes. -/
theorem IsLayeredFlow.eq_zero_of_layeredFlowTotal_eq_zero {w : Fin k → α → α → ℝ}
    (hw : IsLayeredFlow w) {j₀ : Fin k} (h0 : layeredFlowTotal w j₀ = 0)
    (j : Fin k) (u v : α) : w j u v = 0 := by
  have hj : ∑ a : α, ∑ b : α, w j a b = 0 := by
    rw [← layeredFlowTotal_def, hw.layeredFlowTotal_eq j j₀, h0]
  have hu : ∑ b : α, w j u b = 0 :=
    (sum_eq_zero_iff_of_nonneg fun a _ ↦
      sum_nonneg fun b _ ↦ hw.nonneg j a b).mp hj u (mem_univ u)
  exact (sum_eq_zero_iff_of_nonneg fun b _ ↦ hw.nonneg j u b).mp hu v (mem_univ v)

end Defs

/-! ### Existence of a positive-support path -/

section PosPath

variable {α : Type*} [Fintype α]

/-- Starting from a vertex `v` with positive outgoing weight at step `i`, a layered flow admits a
forward extension of positive-weight steps through all remaining layers. -/
private theorem IsLayeredFlow.exists_pos_tail {k : ℕ} {w : Fin k → α → α → ℝ}
    (hw : IsLayeredFlow w) :
    ∀ (d : ℕ) (i : ℕ) (hi : i + d < k) (v : α),
      0 < ∑ x : α, w ⟨i, by omega⟩ v x →
      ∃ τ : Fin (d + 2) → α,
        τ 0 = v ∧
          ∀ (r : Fin (d + 1)),
            0 < w ⟨i + r.val, by omega⟩ (τ r.castSucc) (τ r.succ)
  | 0, i, hi, v, hpos => by
    have hlt : ∑ _x : α, (0 : ℝ) < ∑ x : α, w ⟨i, hi⟩ v x := by simpa using hpos
    obtain ⟨x, _, hx⟩ := exists_lt_of_sum_lt hlt
    refine ⟨Fin.cons v (fun _ ↦ x), rfl, fun r ↦ ?_⟩
    have hr : r = 0 := Fin.ext (by omega)
    subst hr
    simpa using hx
  | d + 1, i, hi, v, hpos => by
    have hi0 : i < k := by omega
    have hi1 : i + 1 < k := by omega
    have hlt : ∑ _x : α, (0 : ℝ) < ∑ x : α, w ⟨i, hi0⟩ v x := by simpa using hpos
    obtain ⟨x, _, hx⟩ := exists_lt_of_sum_lt hlt
    have hin : 0 < ∑ u : α, w ⟨i, hi0⟩ u x := by
      have hle : w ⟨i, hi0⟩ v x ≤ ∑ u : α, w ⟨i, hi0⟩ u x :=
        single_le_sum (fun u _ ↦ hw.nonneg ⟨i, hi0⟩ u x) (mem_univ v)
      exact lt_of_lt_of_le hx hle
    have hout : 0 < ∑ y : α, w ⟨i + 1, hi1⟩ x y := by
      rwa [← hw.balance ⟨i, hi0⟩ hi1 x]
    obtain ⟨τ, hτ0, hτpos⟩ := hw.exists_pos_tail d (i + 1) (by omega) x hout
    refine ⟨Fin.cons v τ, rfl, fun r ↦ ?_⟩
    refine Fin.cases ?_ ?_ r
    · simpa [hτ0] using hx
    · intro r'
      have h := hτpos r'
      have hidx : (⟨i + 1 + r'.val, by omega⟩ : Fin k) = ⟨i + r'.succ.val, by omega⟩ := by
        ext
        simp [Nat.add_comm, Nat.add_left_comm]
      rw [hidx] at h
      simpa using h

/-- If a layered flow of positive depth has strictly positive total flow, then there exists a path
whose edges all have strictly positive weight. -/
theorem IsLayeredFlow.exists_pos_path {k : ℕ} (hk : 0 < k) {w : Fin k → α → α → ℝ}
    (hw : IsLayeredFlow w) (hpos : 0 < layeredFlowTotal w ⟨0, hk⟩) :
    ∃ γ : Fin (k + 1) → α, ∀ j : Fin k, 0 < w j (γ j.castSucc) (γ j.succ) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have hlt : ∑ _u : α, (0 : ℝ) < ∑ u : α, ∑ v : α, w ⟨0, hk⟩ u v := by
    simpa [layeredFlowTotal_def] using hpos
  obtain ⟨u, _, hu⟩ := exists_lt_of_sum_lt hlt
  obtain ⟨τ, _, hτ⟩ := hw.exists_pos_tail d 0 (by omega) u hu
  refine ⟨τ, fun j ↦ ?_⟩
  have h := hτ j
  have hidx : (⟨0 + j.val, by omega⟩ : Fin (d + 1)) = j := by
    ext
    simp
  rwa [hidx] at h

end PosPath

/-! ### Path decomposition of layered flows -/

section PathDecomposition

variable {α : Type*} [Fintype α]

/-- Single-path indicator edge weight of mass `lam` along path `γ`. -/
private def pathWeight {k : ℕ} [DecidableEq α] (γ : Fin (k + 1) → α) (lam : ℝ)
    (j : Fin k) (u v : α) : ℝ :=
  if γ j.castSucc = u ∧ γ j.succ = v then lam else 0

/-- Subtracting a bottleneck mass `lam` along a positive-support path preserves the layered flow
property. -/
private theorem IsLayeredFlow.sub_pathWeight {k : ℕ} [DecidableEq α] {w : Fin k → α → α → ℝ}
    (hw : IsLayeredFlow w) (γ : Fin (k + 1) → α) {lam : ℝ}
    (hlam : ∀ j : Fin k, lam ≤ w j (γ j.castSucc) (γ j.succ)) :
    IsLayeredFlow (fun j u v ↦ w j u v - pathWeight γ lam j u v) := by
  refine ⟨fun j u v ↦ ?_, fun j hj v ↦ ?_⟩
  · dsimp only [pathWeight]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      linarith [hlam j]
    · linarith [hw.nonneg j u v]
  · simp only [sum_sub_distrib, hw.balance j hj v]
    congr 1
    have hL : ∑ u : α, pathWeight γ lam j u v = if γ j.succ = v then lam else 0 := by
      unfold pathWeight
      by_cases hv : γ j.succ = v
      · simp [hv]
      · simp [hv]
    have hR :
        ∑ x : α, pathWeight γ lam ⟨j.val + 1, hj⟩ v x = if γ j.succ = v then lam else 0 := by
      unfold pathWeight
      have hcast : (⟨j.val + 1, hj⟩ : Fin k).castSucc = j.succ := by
        ext
        simp
      rw [hcast]
      by_cases hv : γ j.succ = v
      · simp [hv]
      · simp [hv]
    rw [hL, hR]

/-- Total flow on layer `j` decreases by `lam` when subtracting `pathWeight γ lam`. -/
private theorem layeredFlowTotal_sub_pathWeight {k : ℕ} [DecidableEq α]
    (w : Fin k → α → α → ℝ) (γ : Fin (k + 1) → α) (lam : ℝ) (j : Fin k) :
    layeredFlowTotal (fun j' u v ↦ w j' u v - pathWeight γ lam j' u v) j =
      layeredFlowTotal w j - lam := by
  rw [layeredFlowTotal_def, layeredFlowTotal_def]
  simp only [sum_sub_distrib]
  congr 1
  have hsum : ∑ u : α, ∑ v : α, pathWeight γ lam j u v = lam := by
    unfold pathWeight
    trans ∑ u : α, (if γ j.castSucc = u then lam else 0)
    · refine sum_congr rfl fun u _ ↦ ?_
      by_cases hu : γ j.castSucc = u
      · simp [hu]
      · simp [hu]
    · simp
  exact hsum

/-- Auxiliary strong-induction step for layered-flow path decomposition, parameterized by an upper
bound `n` on the cardinality of the positive-edge support. -/
private theorem IsLayeredFlow.exists_path_decomposition_aux {k : ℕ} (hk : 0 < k)
    [DecidableEq α] :
    ∀ (n : ℕ) (w : Fin k → α → α → ℝ),
      IsLayeredFlow w →
      (univ.filter (fun p : Fin k × α × α ↦ 0 < w p.1 p.2.1 p.2.2)).card ≤ n →
      ∃ (m : ℕ) (γ : Fin m → Fin (k + 1) → α) (lam : Fin m → ℝ),
        (∀ r : Fin m, 0 < lam r) ∧
        (∀ r : Fin m, ∀ j : Fin k, 0 < w j (γ r j.castSucc) (γ r j.succ)) ∧
        (∀ (j : Fin k) (u v : α),
          w j u v = ∑ r : Fin m, if γ r j.castSucc = u ∧ γ r j.succ = v then lam r else 0) ∧
        ∑ r : Fin m, lam r = layeredFlowTotal w ⟨0, hk⟩ := by
  intro n
  induction n with
  | zero =>
    intro w hw hcard
    have hempty : univ.filter (fun p : Fin k × α × α ↦ 0 < w p.1 p.2.1 p.2.2) = ∅ :=
      card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hzero : ∀ (j : Fin k) (u v : α), w j u v = 0 := by
      intro j u v
      have hnot : ¬ 0 < w j u v := by
        intro hpos
        have hmem :
            (j, u, v) ∈ univ.filter (fun p : Fin k × α × α ↦ 0 < w p.1 p.2.1 p.2.2) := by
          simpa using hpos
        rw [hempty] at hmem
        exact notMem_empty _ hmem
      exact le_antisymm (not_lt.mp hnot) (hw.nonneg j u v)
    refine ⟨0, Fin.elim0, Fin.elim0, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, ?_, ?_⟩
    · intro j u v
      simp [hzero j u v]
    · simp [layeredFlowTotal_def, hzero]
  | succ n ih =>
    intro w hw hcard
    by_cases htot : layeredFlowTotal w ⟨0, hk⟩ = 0
    · have hzero : ∀ (j : Fin k) (u v : α), w j u v = 0 :=
        hw.eq_zero_of_layeredFlowTotal_eq_zero htot
      refine ⟨0, Fin.elim0, Fin.elim0, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, ?_, ?_⟩
      · intro j u v
        simp [hzero j u v]
      · simp [htot]
    · have hpos : 0 < layeredFlowTotal w ⟨0, hk⟩ :=
        lt_of_le_of_ne (hw.layeredFlowTotal_nonneg ⟨0, hk⟩) (Ne.symm htot)
      obtain ⟨γ₀, hγ₀⟩ := hw.exists_pos_path hk hpos
      have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
      obtain ⟨jmin, _, hjmin⟩ :=
        exists_min_image (univ : Finset (Fin k)) (fun j ↦ w j (γ₀ j.castSucc) (γ₀ j.succ)) hne
      set lam₀ : ℝ := w jmin (γ₀ jmin.castSucc) (γ₀ jmin.succ)
      have hlam₀_pos : 0 < lam₀ := hγ₀ jmin
      have hlam₀_le : ∀ j : Fin k, lam₀ ≤ w j (γ₀ j.castSucc) (γ₀ j.succ) :=
        fun j ↦ hjmin j (mem_univ j)
      set w' : Fin k → α → α → ℝ := fun j u v ↦ w j u v - pathWeight γ₀ lam₀ j u v
      have hw' : IsLayeredFlow w' := hw.sub_pathWeight γ₀ hlam₀_le
      have hsub :
          univ.filter (fun p : Fin k × α × α ↦ 0 < w' p.1 p.2.1 p.2.2) ⊂
            univ.filter (fun p : Fin k × α × α ↦ 0 < w p.1 p.2.1 p.2.2) := by
        rw [ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro p hp
          simp only [mem_filter, mem_univ, true_and] at hp ⊢
          have hp_nonneg : 0 ≤ pathWeight γ₀ lam₀ p.1 p.2.1 p.2.2 := by
            unfold pathWeight
            split_ifs
            · exact le_of_lt hlam₀_pos
            · exact le_rfl
          linarith
        · intro heq
          have hmem :
              (jmin, γ₀ jmin.castSucc, γ₀ jmin.succ) ∈
                univ.filter (fun p : Fin k × α × α ↦ 0 < w p.1 p.2.1 p.2.2) := by
            simpa using hγ₀ jmin
          rw [← heq] at hmem
          simp only [mem_filter, mem_univ, true_and, w', pathWeight, and_self, ↓reduceIte,
            lam₀, sub_self, lt_self_iff_false] at hmem
      have hcard' :
          (univ.filter (fun p : Fin k × α × α ↦ 0 < w' p.1 p.2.1 p.2.2)).card ≤ n := by
        have hlt := card_lt_card hsub
        omega
      obtain ⟨m, γ', lam', hlam'_pos, hγ'_pos, hw'_eq, hsum'⟩ := ih w' hw' hcard'
      refine ⟨m + 1, Fin.cons γ₀ γ', Fin.cons lam₀ lam', ?_, ?_, ?_, ?_⟩
      · intro r
        exact Fin.cases hlam₀_pos hlam'_pos r
      · intro r j
        refine Fin.cases (hγ₀ j) (fun r' ↦ ?_) r
        simp only [Fin.cons_succ]
        have hpos' : 0 < w' j (γ' r' j.castSucc) (γ' r' j.succ) := hγ'_pos r' j
        have hpw : 0 ≤ pathWeight γ₀ lam₀ j (γ' r' j.castSucc) (γ' r' j.succ) := by
          unfold pathWeight
          split_ifs
          · exact le_of_lt hlam₀_pos
          · exact le_rfl
        dsimp only [w'] at hpos'
        linarith
      · intro j u v
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hrec := hw'_eq j u v
        dsimp only [w', pathWeight] at hrec
        linarith
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hsum']
        have htot' : layeredFlowTotal w' ⟨0, hk⟩ = layeredFlowTotal w ⟨0, hk⟩ - lam₀ :=
          layeredFlowTotal_sub_pathWeight w γ₀ lam₀ ⟨0, hk⟩
        linarith

/-- **Path Decomposition Theorem for Layered Flows**: every layered flow `w` of positive depth `k`
on a finite vertex type `α` admits a finite decomposition into positively weighted full-length
paths supported on the positive edges of `w`, whose weights sum to the total flow of `w`. -/
theorem IsLayeredFlow.exists_path_decomposition {k : ℕ} (hk : 0 < k)
    {w : Fin k → α → α → ℝ} (hw : IsLayeredFlow w) :
    ∃ (m : ℕ) (γ : Fin m → Fin (k + 1) → α) (lam : Fin m → ℝ),
      (∀ r : Fin m, 0 < lam r) ∧
      (∀ r : Fin m, ∀ j : Fin k, 0 < w j (γ r j.castSucc) (γ r j.succ)) ∧
      (∀ (j : Fin k) (u v : α),
        w j u v = ∑ r : Fin m,
          @ite ℝ (γ r j.castSucc = u ∧ γ r j.succ = v) (Classical.propDecidable _) (lam r) 0) ∧
      ∑ r : Fin m, lam r = layeredFlowTotal w ⟨0, hk⟩ := by
  classical
  have h := IsLayeredFlow.exists_path_decomposition_aux (α := α) hk
    (univ.filter (fun p : Fin k × α × α ↦ 0 < w p.1 p.2.1 p.2.2)).card w hw le_rfl
  obtain ⟨m, γ, lam, h1, h2, h3, h4⟩ := h
  refine ⟨m, γ, lam, h1, h2, fun j u v ↦ ?_, h4⟩
  rw [h3 j u v]
  exact sum_congr rfl fun r _ ↦ by split_ifs <;> rfl

end PathDecomposition

/-! ### Weighted path-length identity and averaging corollaries -/

section PathLength

variable {α : Type*} [Fintype α]

/-- If edge weights `w` decompose as a weighted sum of paths `(γ r, lam r)`, then the
weight-averaged total path length equals the inner product of the step-indexed length function
`len` with `w`. -/
theorem sum_mul_pathLength_eq_sum_mul_weight {k m : ℕ}
    (len w : Fin k → α → α → ℝ) (γ : Fin m → Fin (k + 1) → α) (lam : Fin m → ℝ)
    (hw : ∀ (j : Fin k) (u v : α),
      w j u v = ∑ r : Fin m,
        @ite ℝ (γ r j.castSucc = u ∧ γ r j.succ = v) (Classical.propDecidable _) (lam r) 0) :
    ∑ r : Fin m, lam r * (∑ j : Fin k, len j (γ r j.castSucc) (γ r j.succ)) =
      ∑ j : Fin k, ∑ u : α, ∑ v : α, len j u v * w j u v := by
  classical
  calc
    ∑ r : Fin m, lam r * (∑ j : Fin k, len j (γ r j.castSucc) (γ r j.succ))
        = ∑ r : Fin m, ∑ j : Fin k, lam r * len j (γ r j.castSucc) (γ r j.succ) := by
          refine sum_congr rfl fun r _ ↦ mul_sum _ _ _
    _ = ∑ j : Fin k, ∑ r : Fin m, lam r * len j (γ r j.castSucc) (γ r j.succ) := sum_comm
    _ = ∑ j : Fin k, ∑ u : α, ∑ v : α, len j u v * w j u v := by
          refine sum_congr rfl fun j _ ↦ ?_
          have hwj : ∀ u v : α,
              w j u v =
                ∑ r : Fin m, if γ r j.castSucc = u ∧ γ r j.succ = v then lam r else 0 := by
            intro u v
            rw [hw j u v]
            exact sum_congr rfl fun r _ ↦ by split_ifs <;> rfl
          simp_rw [hwj, mul_sum]
          trans ∑ r : Fin m, ∑ u : α, ∑ v : α,
            len j u v * (if γ r j.castSucc = u ∧ γ r j.succ = v then lam r else 0)
          · refine sum_congr rfl fun r _ ↦ ?_
            symm
            trans ∑ u : α, (if γ r j.castSucc = u then
                len j u (γ r j.succ) * lam r else 0)
            · refine sum_congr rfl fun u _ ↦ ?_
              by_cases hu : γ r j.castSucc = u
              · simp [hu]
              · simp [hu]
            · simp [mul_comm]
          · rw [sum_comm]
            refine sum_congr rfl fun u _ ↦ sum_comm

/-- **Averaging Corollary for Layered Flows**: for any layered flow `w` of positive depth with
strictly positive total weight and any step-indexed edge-length function `len`, there exists a
positive-support path whose length scaled by the total flow is at most the `w`-weighted total edge
length. -/
theorem IsLayeredFlow.exists_pos_path_length_le {k : ℕ} (hk : 0 < k)
    {w : Fin k → α → α → ℝ} (hw : IsLayeredFlow w)
    (hpos : 0 < layeredFlowTotal w ⟨0, hk⟩) (len : Fin k → α → α → ℝ) :
    ∃ γ : Fin (k + 1) → α,
      (∀ j : Fin k, 0 < w j (γ j.castSucc) (γ j.succ)) ∧
        layeredFlowTotal w ⟨0, hk⟩ * (∑ j : Fin k, len j (γ j.castSucc) (γ j.succ)) ≤
          ∑ j : Fin k, ∑ u : α, ∑ v : α, len j u v * w j u v := by
  obtain ⟨m, γ, lam, hlam_pos, hγ_pos, hw_eq, hsum_lam⟩ := hw.exists_path_decomposition hk
  have hm : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm'
    simp at hsum_lam
    linarith
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
  obtain ⟨r₀, _, hr₀⟩ :=
    exists_min_image (univ : Finset (Fin m))
      (fun r ↦ ∑ j : Fin k, len j (γ r j.castSucc) (γ r j.succ)) hne
  refine ⟨γ r₀, hγ_pos r₀, ?_⟩
  rw [← hsum_lam, sum_mul, ← sum_mul_pathLength_eq_sum_mul_weight len w γ lam hw_eq]
  exact sum_le_sum fun r _ ↦
    mul_le_mul_of_nonneg_left (hr₀ r (mem_univ r)) (le_of_lt (hlam_pos r))

/-- Unit-total specialization of `IsLayeredFlow.exists_pos_path_length_le`: when the total flow
equals `1`, there exists a positive-support path whose length is at most the `w`-weighted sum of
edge lengths. -/
theorem IsLayeredFlow.exists_pos_path_length_le_of_total_eq_one {k : ℕ} (hk : 0 < k)
    {w : Fin k → α → α → ℝ} (hw : IsLayeredFlow w)
    (h1 : layeredFlowTotal w ⟨0, hk⟩ = 1) (len : Fin k → α → α → ℝ) :
    ∃ γ : Fin (k + 1) → α,
      (∀ j : Fin k, 0 < w j (γ j.castSucc) (γ j.succ)) ∧
        ∑ j : Fin k, len j (γ j.castSucc) (γ j.succ) ≤
          ∑ j : Fin k, ∑ u : α, ∑ v : α, len j u v * w j u v := by
  obtain ⟨γ, hγ, hle⟩ := hw.exists_pos_path_length_le hk (by linarith) len
  exact ⟨γ, hγ, by simpa [h1] using hle⟩

end PathLength

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- Nontrivial balanced layered flow on `Fin 2` of depth `2` with total weight `3`. -/
private def sampleLayeredFlow (j u v : Fin 2) : ℝ :=
  if j = 0 then
    if u = 0 ∧ v = 0 then 2 else if u = 0 ∧ v = 1 then 1 else 0
  else
    if u = 0 ∧ v = 1 then 2 else if u = 1 ∧ v = 0 then 1 else 0

/-- Positive witness on `Fin 2` with depth `2`: there exists a layered flow with strictly positive
total weight. -/
theorem exists_nontrivial_isLayeredFlow :
    ∃ w : Fin 2 → Fin 2 → Fin 2 → ℝ,
      IsLayeredFlow w ∧ 0 < layeredFlowTotal w ⟨0, by decide⟩ := by
  refine ⟨sampleLayeredFlow, ⟨?_, ?_⟩, ?_⟩
  · intro j u v
    fin_cases j <;> fin_cases u <;> fin_cases v <;> norm_num [sampleLayeredFlow]
  · intro j hj v
    fin_cases j
    · fin_cases v <;> norm_num [sampleLayeredFlow, Fin.sum_univ_two]
    · simp at hj
  · norm_num [layeredFlowTotal_def, sampleLayeredFlow, Fin.sum_univ_two]

/-- Negative witness on `Fin 2` with depth `2` violating intermediate-layer flow conservation while
remaining nonnegative. -/
theorem exists_not_isLayeredFlow_balance :
    ∃ w : Fin 2 → Fin 2 → Fin 2 → ℝ,
      (∀ j u v, 0 ≤ w j u v) ∧ ¬ IsLayeredFlow w := by
  refine ⟨fun j u v ↦ if j = 0 ∧ u = 0 ∧ v = 0 then 1 else 0, ?_, ?_⟩
  · intro j u v
    dsimp only
    split_ifs <;> norm_num
  · intro hw
    have hbal := hw.balance ⟨0, by decide⟩ (by decide) 0
    norm_num [Fin.sum_univ_two] at hbal

/-- Negative witness on `Fin 2` with depth `2` violating edge-weight nonnegativity while
satisfying intermediate-layer flow conservation. -/
theorem exists_not_isLayeredFlow_nonneg :
    ∃ w : Fin 2 → Fin 2 → Fin 2 → ℝ,
      (∀ (j : Fin 2) (hj : j.val + 1 < 2) (v : Fin 2),
        ∑ u : Fin 2, w j u v = ∑ x : Fin 2, w ⟨j.val + 1, hj⟩ v x) ∧
      ¬ IsLayeredFlow w := by
  refine ⟨fun _ _ _ ↦ (-1 : ℝ), ?_, ?_⟩
  · intro j hj v
    simp
  · intro hw
    have hnn := hw.nonneg ⟨0, by decide⟩ 0 0
    norm_num at hnn

end Witnesses

end Combinatorics.Network
