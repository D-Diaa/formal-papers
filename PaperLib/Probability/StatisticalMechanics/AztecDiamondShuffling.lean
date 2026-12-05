/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.StatisticalMechanics.AztecDiamond

import PaperLib.Probability.StatisticalMechanics.UrbanRenewal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Aztec Diamond Domino-Shuffling Partition Function Recurrence and Level Dynamics

This module develops the full-plane integer-indexed domino-shuffling dynamics and proves the exact
partition function recurrence for weighted Aztec diamond dimer models under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.aztecFullLevel`, `ProbabilityTheory.aztecFullLevel_def`,
  `ProbabilityTheory.aztecFullLevel_zero`, `ProbabilityTheory.aztecFullLevel_ofNat`,
  `ProbabilityTheory.aztecFullLevel_neg_ofNat`, `ProbabilityTheory.aztecFullLevel_pos`,
  `ProbabilityTheory.aztecFullLevel_succ`, `ProbabilityTheory.aztecFullLevel_sub_one`,
  `ProbabilityTheory.aztecFullLevel_add`.
* `ProbabilityTheory.aztecDownshuffleStep`, `ProbabilityTheory.aztecDownshuffleStep_def`,
  `ProbabilityTheory.aztecDownshuffleStep_fst`, `ProbabilityTheory.aztecDownshuffleStep_snd`,
  `ProbabilityTheory.aztecDownshuffleStep_pos`.
* `ProbabilityTheory.aztecDownshuffleIter`, `ProbabilityTheory.aztecDownshuffleIter_zero`,
  `ProbabilityTheory.aztecDownshuffleIter_succ`, `ProbabilityTheory.aztecDownshuffleIter_pos`.
* `ProbabilityTheory.aztecDownshuffleProdFactor`,
  `ProbabilityTheory.aztecDownshuffleProdFactor_zero`,
  `ProbabilityTheory.aztecDownshuffleProdFactor_succ`,
  `ProbabilityTheory.aztecDownshuffleProdFactor_pos`.
* `ProbabilityTheory.aztecPartitionFn_succ`,
  `ProbabilityTheory.aztecPartitionFn_eq_prod_downshuffleIter`,
  `ProbabilityTheory.aztecPartitionFn_eq_downshuffleProdFactor_zero`.
* `ProbabilityTheory.aztecPartitionFn_two_const_one`,
  `ProbabilityTheory.aztecFullLevel_const_one`.
-/

public section

open scoped BigOperators
open SimpleGraph

namespace ProbabilityTheory

section FullPlaneLevel

/-- Full-plane `ℤ`-indexed domino-shuffling iteration on weight pairs `(a, b)`, iterating
`aztecFullUpshuffle` for `n ≥ 0` and `aztecFullDownshuffle` for `n < 0`. -/
noncomputable def aztecFullLevel (n : ℤ) (ab : (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ)) :
    (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ) :=
  if 0 ≤ n then aztecFullUpshuffle^[n.toNat] ab
  else aztecFullDownshuffle^[(-n).toNat] ab

/-- Unfolding formula for `ProbabilityTheory.aztecFullLevel`. -/
theorem aztecFullLevel_def (n : ℤ) (ab : (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ)) :
    aztecFullLevel n ab =
      if 0 ≤ n then aztecFullUpshuffle^[n.toNat] ab
      else aztecFullDownshuffle^[(-n).toNat] ab := by
  rfl

/-- At level `0`, `aztecFullLevel` returns the initial weight pair. -/
@[simp] theorem aztecFullLevel_zero (ab : (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ)) :
    aztecFullLevel 0 ab = ab := by
  simp [aztecFullLevel_def]

/-- For nonnegative integers `k : ℕ`, `aztecFullLevel (k : ℤ)` equals `k` upshuffle steps. -/
theorem aztecFullLevel_ofNat (k : ℕ) (ab : (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ)) :
    aztecFullLevel (k : ℤ) ab = aztecFullUpshuffle^[k] ab := by
  rw [aztecFullLevel_def, ite_eq_left_iff.mpr (fun h ↦ absurd (Int.natCast_nonneg k) h)]
  simp

/-- For negated natural numbers `-(k : ℤ)`, `aztecFullLevel` equals `k` downshuffle steps. -/
theorem aztecFullLevel_neg_ofNat (k : ℕ) (ab : (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ)) :
    aztecFullLevel (-(k : ℤ)) ab = aztecFullDownshuffle^[k] ab := by
  rcases k with _ | k
  · simp
  · have hneg : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
    rw [aztecFullLevel_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hneg), neg_neg,
      Int.toNat_natCast]

private lemma aztecFullUpshuffle_iterate_pos :
    ∀ (k : ℕ) {ab : (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ)},
      (∀ i j, 0 < ab.1 i j) → (∀ i j, 0 < ab.2 i j) →
      (∀ i j, 0 < (aztecFullUpshuffle^[k] ab).1 i j) ∧
        (∀ i j, 0 < (aztecFullUpshuffle^[k] ab).2 i j)
  | 0, _, ha, hb => ⟨ha, hb⟩
  | k + 1, ab, ha, hb => by
    rw [Function.iterate_succ_apply']
    exact aztecFullUpshuffle_pos
      (aztecFullUpshuffle_iterate_pos k ha hb).1
      (aztecFullUpshuffle_iterate_pos k ha hb).2

private lemma aztecFullDownshuffle_iterate_pos :
    ∀ (k : ℕ) {ab : (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ)},
      (∀ i j, 0 < ab.1 i j) → (∀ i j, 0 < ab.2 i j) →
      (∀ i j, 0 < (aztecFullDownshuffle^[k] ab).1 i j) ∧
        (∀ i j, 0 < (aztecFullDownshuffle^[k] ab).2 i j)
  | 0, _, ha, hb => ⟨ha, hb⟩
  | k + 1, ab, ha, hb => by
    rw [Function.iterate_succ_apply']
    exact aztecFullDownshuffle_pos
      (aztecFullDownshuffle_iterate_pos k ha hb).1
      (aztecFullDownshuffle_iterate_pos k ha hb).2

/-- `aztecFullLevel` preserves entrywise strict positivity at every integer level `n : ℤ`. -/
theorem aztecFullLevel_pos (n : ℤ) {ab : (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ)}
    (ha : ∀ i j, 0 < ab.1 i j) (hb : ∀ i j, 0 < ab.2 i j) :
    (∀ i j, 0 < (aztecFullLevel n ab).1 i j) ∧ (∀ i j, 0 < (aztecFullLevel n ab).2 i j) := by
  rw [aztecFullLevel_def]
  split_ifs
  · exact aztecFullUpshuffle_iterate_pos n.toNat ha hb
  · exact aztecFullDownshuffle_iterate_pos (-n).toNat ha hb

/-- Advancing `aztecFullLevel` from level `n` to `n + 1` applies `aztecFullUpshuffle` under
strictly positive initial weights. -/
theorem aztecFullLevel_succ (n : ℤ) {ab : (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ)}
    (ha : ∀ i j, 0 < ab.1 i j) (hb : ∀ i j, 0 < ab.2 i j) :
    aztecFullLevel (n + 1) ab = aztecFullUpshuffle (aztecFullLevel n ab) := by
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    rw [← Nat.cast_succ, aztecFullLevel_ofNat, aztecFullLevel_ofNat,
      Function.iterate_succ_apply']
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    have hsucc : (-((k + 1 : ℕ) : ℤ) + 1) = -(k : ℤ) := by push_cast; omega
    rw [hsucc, aztecFullLevel_neg_ofNat, aztecFullLevel_neg_ofNat, Function.iterate_succ_apply']
    have hpos := aztecFullDownshuffle_iterate_pos k ha hb
    exact (aztecFullUpshuffle_downshuffle hpos.1 hpos.2).symm

/-- Stepping `aztecFullLevel` back from level `n` to `n - 1` applies `aztecFullDownshuffle` under
strictly positive initial weights. -/
theorem aztecFullLevel_sub_one (n : ℤ) {ab : (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ)}
    (ha : ∀ i j, 0 < ab.1 i j) (hb : ∀ i j, 0 < ab.2 i j) :
    aztecFullLevel (n - 1) ab = aztecFullDownshuffle (aztecFullLevel n ab) := by
  have hpos := aztecFullLevel_pos (n - 1) ha hb
  have hsucc := aztecFullLevel_succ (n - 1) ha hb
  rw [sub_add_cancel] at hsucc
  rw [hsucc]
  exact (aztecFullDownshuffle_upshuffle hpos.1 hpos.2).symm

/-- Group action law for `aztecFullLevel`: `aztecFullLevel (m + n) ab` equals
`aztecFullLevel m (aztecFullLevel n ab)` under strictly positive weights. -/
theorem aztecFullLevel_add (m n : ℤ) {ab : (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ)}
    (ha : ∀ i j, 0 < ab.1 i j) (hb : ∀ i j, 0 < ab.2 i j) :
    aztecFullLevel (m + n) ab = aztecFullLevel m (aztecFullLevel n ab) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hpos := aztecFullLevel_pos n ha hb
    rw [add_right_comm, aztecFullLevel_succ (k + n) ha hb, ih,
      aztecFullLevel_succ k hpos.1 hpos.2]
  | pred k ih =>
    have hpos := aztecFullLevel_pos n ha hb
    rw [sub_add_eq_add_sub, aztecFullLevel_sub_one (-(k : ℤ) + n) ha hb, ih,
      aztecFullLevel_sub_one (-(k : ℤ)) hpos.1 hpos.2]

end FullPlaneLevel

section FiniteDownshuffleIteration

/-- Single finite downshuffle step mapping a size-`(n + 1)` weight pair `(a, b)` to a size-`n`
weight pair `(aztecDownshuffleA a b, aztecDownshuffleB a b)`. -/
noncomputable def aztecDownshuffleStep {n : ℕ}
    (ab : (Fin (n + 1) → Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin (n + 1) → ℝ)) :
    (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) :=
  (aztecDownshuffleA ab.1 ab.2, aztecDownshuffleB ab.1 ab.2)

/-- Unfolding formula for `ProbabilityTheory.aztecDownshuffleStep`. -/
theorem aztecDownshuffleStep_def {n : ℕ}
    (ab : (Fin (n + 1) → Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin (n + 1) → ℝ)) :
    aztecDownshuffleStep ab = (aztecDownshuffleA ab.1 ab.2, aztecDownshuffleB ab.1 ab.2) := by
  rfl

/-- First coordinate of `ProbabilityTheory.aztecDownshuffleStep`. -/
@[simp] theorem aztecDownshuffleStep_fst {n : ℕ}
    (ab : (Fin (n + 1) → Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin (n + 1) → ℝ)) :
    (aztecDownshuffleStep ab).1 = aztecDownshuffleA ab.1 ab.2 := by
  rfl

/-- Second coordinate of `ProbabilityTheory.aztecDownshuffleStep`. -/
@[simp] theorem aztecDownshuffleStep_snd {n : ℕ}
    (ab : (Fin (n + 1) → Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin (n + 1) → ℝ)) :
    (aztecDownshuffleStep ab).2 = aztecDownshuffleB ab.1 ab.2 := by
  rfl

/-- `aztecDownshuffleStep` preserves entrywise strict positivity. -/
theorem aztecDownshuffleStep_pos {n : ℕ}
    {ab : (Fin (n + 1) → Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin (n + 1) → ℝ)}
    (ha : ∀ i j, 0 < ab.1 i j) (hb : ∀ i j, 0 < ab.2 i j) :
    (∀ i j, 0 < (aztecDownshuffleStep ab).1 i j) ∧
      (∀ i j, 0 < (aztecDownshuffleStep ab).2 i j) :=
  ⟨fun i j ↦ aztecDownshuffleA_pos ha hb i j, fun i j ↦ aztecDownshuffleB_pos ha hb i j⟩

/-- `k`-step finite downshuffle reducing size-`(n + k)` weights to size-`n` weights. -/
noncomputable def aztecDownshuffleIter (n : ℕ) : (k : ℕ) →
    (Fin (n + k) → Fin (n + k) → ℝ) × (Fin (n + k) → Fin (n + k) → ℝ) →
    (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)
  | 0, ab => ab
  | k + 1, ab => aztecDownshuffleIter n k (aztecDownshuffleStep ab)

/-- Base case `k = 0` of `ProbabilityTheory.aztecDownshuffleIter`. -/
@[simp] theorem aztecDownshuffleIter_zero (n : ℕ)
    (ab : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) :
    aztecDownshuffleIter n 0 ab = ab := by
  rfl

/-- Inductive step `k + 1` of `ProbabilityTheory.aztecDownshuffleIter`. -/
@[simp] theorem aztecDownshuffleIter_succ (n k : ℕ)
    (ab : (Fin (n + k + 1) → Fin (n + k + 1) → ℝ) × (Fin (n + k + 1) → Fin (n + k + 1) → ℝ)) :
    aztecDownshuffleIter n (k + 1) ab = aztecDownshuffleIter n k (aztecDownshuffleStep ab) := by
  rfl

/-- `aztecDownshuffleIter` preserves entrywise strict positivity. -/
theorem aztecDownshuffleIter_pos (n : ℕ) :
    ∀ (k : ℕ)
      {ab : (Fin (n + k) → Fin (n + k) → ℝ) × (Fin (n + k) → Fin (n + k) → ℝ)},
      (∀ i j, 0 < ab.1 i j) → (∀ i j, 0 < ab.2 i j) →
      (∀ i j, 0 < (aztecDownshuffleIter n k ab).1 i j) ∧
        (∀ i j, 0 < (aztecDownshuffleIter n k ab).2 i j)
  | 0, _, ha, hb => ⟨ha, hb⟩
  | k + 1, ab, ha, hb => by
    rw [aztecDownshuffleIter_succ]
    have hstep := aztecDownshuffleStep_pos ha hb
    exact aztecDownshuffleIter_pos n k hstep.1 hstep.2

/-- Cumulative row-sum prefactor accumulated across `k` finite downshuffle steps from size
`n + k` down to size `n`. -/
noncomputable def aztecDownshuffleProdFactor (n : ℕ) : (k : ℕ) →
    (Fin (n + k) → Fin (n + k) → ℝ) × (Fin (n + k) → Fin (n + k) → ℝ) → ℝ
  | 0, _ => 1
  | k + 1, ab =>
      (∏ j : Fin (n + k + 1), (ab.1 0 j + ab.2 0 j)) *
        aztecDownshuffleProdFactor n k (aztecDownshuffleStep ab)

/-- Base case `k = 0` of `ProbabilityTheory.aztecDownshuffleProdFactor`. -/
@[simp] theorem aztecDownshuffleProdFactor_zero (n : ℕ)
    (ab : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) :
    aztecDownshuffleProdFactor n 0 ab = 1 := by
  rfl

/-- Inductive step `k + 1` of `ProbabilityTheory.aztecDownshuffleProdFactor`. -/
@[simp] theorem aztecDownshuffleProdFactor_succ (n k : ℕ)
    (ab : (Fin (n + k + 1) → Fin (n + k + 1) → ℝ) × (Fin (n + k + 1) → Fin (n + k + 1) → ℝ)) :
    aztecDownshuffleProdFactor n (k + 1) ab =
      (∏ j : Fin (n + k + 1), (ab.1 0 j + ab.2 0 j)) *
        aztecDownshuffleProdFactor n k (aztecDownshuffleStep ab) := by
  rfl

/-- Strict positivity of `aztecDownshuffleProdFactor` under strictly positive weights. -/
theorem aztecDownshuffleProdFactor_pos (n : ℕ) :
    ∀ (k : ℕ)
      {ab : (Fin (n + k) → Fin (n + k) → ℝ) × (Fin (n + k) → Fin (n + k) → ℝ)},
      (∀ i j, 0 < ab.1 i j) → (∀ i j, 0 < ab.2 i j) →
      0 < aztecDownshuffleProdFactor n k ab
  | 0, _, _, _ => zero_lt_one
  | k + 1, ab, ha, hb => by
    rw [aztecDownshuffleProdFactor_succ]
    have hrow : 0 < ∏ j : Fin (n + k + 1), (ab.1 0 j + ab.2 0 j) :=
      Finset.prod_pos fun j _ ↦ add_pos (ha 0 j) (hb 0 j)
    have hstep := aztecDownshuffleStep_pos ha hb
    exact mul_pos hrow (aztecDownshuffleProdFactor_pos n k hstep.1 hstep.2)

end FiniteDownshuffleIteration

section PartitionFunctionRecurrence

private lemma dimerPartitionFn_congr {V : Type*} [Fintype V]
    (G : SimpleGraph V) {w₁ w₂ : Sym2 V → ℝ} (h : ∀ e ∈ G.edgeSet, w₁ e = w₂ e) :
    dimerPartitionFn G w₁ = dimerPartitionFn G w₂ := by
  rw [dimerPartitionFn_def, dimerPartitionFn_def]
  exact Finset.sum_congr rfl fun M _ ↦ dimerWeight_congr fun e he ↦ h e (M.mem_edgeSet he)

private abbrev AztecFace (n : ℕ) : Type := Fin (n + 1) × Fin (n + 1)

private abbrev AztecInner (n : ℕ) : Type := AztecFace n × Fin 4

private abbrev AztecFullV (n : ℕ) : Type := AztecVertex (n + 1) ⊕ AztecInner n

private def aztecSiteOuter {n : ℕ} (i j : Fin (n + 1)) : Fin 4 → AztecVertex (n + 1)
  | 0 => .white i j.castSucc
  | 1 => .black i.castSucc j
  | 2 => .black i.succ j
  | 3 => .white i j.succ

private def aztecFaceEdge {n : ℕ} (p : AztecFace n) (e : Sym2 (AztecVertex (n + 1))) : Prop :=
  e = aztecNWEdge p.1 p.2 ∨ e = aztecSWEdge p.1 p.2 ∨
    e = aztecNEEdge p.1 p.2 ∨ e = aztecSEEdge p.1 p.2

private def aztecInnerAdj (k₁ k₂ : Fin 4) : Prop :=
  s(k₁, k₂) = s(1, 0) ∨ s(k₁, k₂) = s(0, 2) ∨ s(k₁, k₂) = s(3, 1) ∨ s(k₁, k₂) = s(3, 2)

private lemma aztecFaceEdge_mem_edgeSet {n : ℕ} {p : AztecFace n}
    {e : Sym2 (AztecVertex (n + 1))} (h : aztecFaceEdge p e) :
    e ∈ (aztecGraph (n + 1)).edgeSet := by
  rcases h with rfl | rfl | rfl | rfl
  · exact aztecNWEdge_mem_edgeSet p.1 p.2
  · exact aztecSWEdge_mem_edgeSet p.1 p.2
  · exact aztecNEEdge_mem_edgeSet p.1 p.2
  · exact aztecSEEdge_mem_edgeSet p.1 p.2

private lemma aztecFaceEdge_unique {n : ℕ} {p q : AztecFace n}
    {e : Sym2 (AztecVertex (n + 1))} (hp : aztecFaceEdge p e) (hq : aztecFaceEdge q e) :
    p = q := by
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with h | h | h | h <;>
    first
    | exact aztecNWEdge_injective h | exact aztecSWEdge_injective h
    | exact aztecNEEdge_injective h | exact aztecSEEdge_injective h
    | exact absurd h (aztecNWEdge_ne_aztecSWEdge _ _ _ _)
    | exact absurd h (aztecNWEdge_ne_aztecNEEdge _ _ _ _)
    | exact absurd h (aztecNWEdge_ne_aztecSEEdge _ _ _ _)
    | exact absurd h (aztecSWEdge_ne_aztecNEEdge _ _ _ _)
    | exact absurd h (aztecSWEdge_ne_aztecSEEdge _ _ _ _)
    | exact absurd h (aztecNEEdge_ne_aztecSEEdge _ _ _ _)
    | exact absurd h.symm (aztecNWEdge_ne_aztecSWEdge _ _ _ _)
    | exact absurd h.symm (aztecNWEdge_ne_aztecNEEdge _ _ _ _)
    | exact absurd h.symm (aztecNWEdge_ne_aztecSEEdge _ _ _ _)
    | exact absurd h.symm (aztecSWEdge_ne_aztecNEEdge _ _ _ _)
    | exact absurd h.symm (aztecSWEdge_ne_aztecSEEdge _ _ _ _)
    | exact absurd h.symm (aztecNEEdge_ne_aztecSEEdge _ _ _ _)

private noncomputable def aztecInnerWeight {n : ℕ} (a b : Fin (n + 1) → Fin (n + 1) → ℝ)
    (p : AztecFace n) (k₁ k₂ : Fin 4) : ℝ :=
  if s(k₁, k₂) = s(1, 0) then 1 / (a p.1 p.2 + b p.1 p.2)
  else if s(k₁, k₂) = s(0, 2) then b p.1 p.2 / (a p.1 p.2 + b p.1 p.2)
  else if s(k₁, k₂) = s(3, 1) then 1 / (a p.1 p.2 + b p.1 p.2)
  else if s(k₁, k₂) = s(3, 2) then a p.1 p.2 / (a p.1 p.2 + b p.1 p.2)
  else 0

private lemma aztecInnerWeight_symm {n : ℕ} (a b : Fin (n + 1) → Fin (n + 1) → ℝ)
    (p : AztecFace n) (k₁ k₂ : Fin 4) :
    aztecInnerWeight a b p k₁ k₂ = aztecInnerWeight a b p k₂ k₁ := by
  simp [aztecInnerWeight, Sym2.eq_swap]

/-! #### Step 1: Simultaneous urban renewal across all `(n + 1)²` faces -/

private abbrev PartV (n : ℕ) (S : Finset (AztecFace n)) : Type :=
  AztecVertex (n + 1) ⊕ ({p : AztecFace n // p ∈ S} × Fin 4)

private def aztecPartGraph (n : ℕ) (S T : Finset (AztecFace n)) : SimpleGraph (PartV n S) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => ∃ p ∈ T, aztecFaceEdge p s(u, v)
    | Sum.inl u, Sum.inr (p, k) | Sum.inr (p, k), Sum.inl u => u = aztecSiteOuter p.1.1 p.1.2 k
    | Sum.inr (p, k₁), Sum.inr (q, k₂) => p = q ∧ aztecInnerAdj k₁ k₂
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> try exact h
    · rcases h with ⟨p, hp, hfe⟩; exact ⟨p, hp, by rwa [Sym2.eq_swap]⟩
    · exact ⟨h.1.symm, by simpa [aztecInnerAdj, Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl u =>
      rcases h with ⟨_, _, hfe⟩
      exact (aztecGraph (n + 1)).loopless.irrefl u (aztecFaceEdge_mem_edgeSet hfe)
    | inr pk => rcases pk with ⟨_, k⟩; have hk := h.2; fin_cases k <;> simp [aztecInnerAdj] at hk⟩

private lemma aztecPartGraph_adj_inl_inl {n : ℕ} (S T : Finset (AztecFace n))
    (u v : AztecVertex (n + 1)) :
    (aztecPartGraph n S T).Adj (Sum.inl u) (Sum.inl v) ↔
      ∃ p ∈ T, aztecFaceEdge p s(u, v) := Iff.rfl

private lemma aztecPartGraph_adj_inl_inr {n : ℕ} (S T : Finset (AztecFace n))
    (u : AztecVertex (n + 1)) (p : {p : AztecFace n // p ∈ S}) (k : Fin 4) :
    (aztecPartGraph n S T).Adj (Sum.inl u) (Sum.inr (p, k)) ↔
      u = aztecSiteOuter p.1.1 p.1.2 k := Iff.rfl

private lemma aztecPartGraph_adj_inr_inl {n : ℕ} (S T : Finset (AztecFace n))
    (p : {p : AztecFace n // p ∈ S}) (k : Fin 4) (u : AztecVertex (n + 1)) :
    (aztecPartGraph n S T).Adj (Sum.inr (p, k)) (Sum.inl u) ↔
      u = aztecSiteOuter p.1.1 p.1.2 k := Iff.rfl

private lemma aztecPartGraph_adj_inr_inr {n : ℕ} (S T : Finset (AztecFace n))
    (p q : {p : AztecFace n // p ∈ S}) (k₁ k₂ : Fin 4) :
    (aztecPartGraph n S T).Adj (Sum.inr (p, k₁)) (Sum.inr (q, k₂)) ↔
      p = q ∧ aztecInnerAdj k₁ k₂ := Iff.rfl

private noncomputable def aztecPartWeight {n : ℕ} (a b : Fin (n + 1) → Fin (n + 1) → ℝ)
    (S : Finset (AztecFace n)) : Sym2 (PartV n S) → ℝ :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | Sum.inl u, Sum.inl v => aztecStdWeight a b s(u, v)
    | Sum.inl _, Sum.inr _ | Sum.inr _, Sum.inl _ => 1
    | Sum.inr (p, k₁), Sum.inr (q, k₂) =>
      if p = q then aztecInnerWeight a b p.1 k₁ k₂ else 0,
    fun x y ↦ by
      dsimp only
      cases x with
      | inl u => cases y with | inl v => simp [Sym2.eq_swap] | inr _ => rfl
      | inr pk =>
        cases y with
        | inl _ => rfl
        | inr qk =>
          rcases pk with ⟨p, k₁⟩; rcases qk with ⟨q, k₂⟩
          by_cases h : p = q <;> [subst h; skip] <;> simp [*, aztecInnerWeight_symm, Ne.symm]⟩

private lemma not_mem_compl_of_faceEdge {n : ℕ} {S : Finset (AztecFace n)} {p₀ : AztecFace n}
    {u v : AztecVertex (n + 1)} (h0 : aztecFaceEdge p₀ s(u, v))
    (h : ∃ p ∈ (insert p₀ S)ᶜ, aztecFaceEdge p s(u, v)) : False := by
  rcases h with ⟨p, hp, hfe⟩; obtain rfl := aztecFaceEdge_unique hfe h0; simp at hp

private def aztecPartSite {n : ℕ} (S : Finset (AztecFace n)) (p₀ : AztecFace n) :
    SimpleGraph.SpiderSite (aztecPartGraph n S (insert p₀ S)ᶜ) where
  A := Sum.inl (aztecSiteOuter p₀.1 p₀.2 0)
  B := Sum.inl (aztecSiteOuter p₀.1 p₀.2 1)
  C := Sum.inl (aztecSiteOuter p₀.1 p₀.2 2)
  D := Sum.inl (aztecSiteOuter p₀.1 p₀.2 3)
  hAB := by simp [aztecSiteOuter]
  hAC := by simp [aztecSiteOuter]
  hAD h := by
    have hv := congrArg (fun x : PartV n S ↦ match x with
      | Sum.inl (.white _ j) => j.val | _ => 0) h
    dsimp [aztecSiteOuter] at hv; omega
  hBC h := by
    have hv := congrArg (fun x : PartV n S ↦ match x with
      | Sum.inl (.black i _) => i.val | _ => 0) h
    dsimp [aztecSiteOuter] at hv; omega
  hBD := by simp [aztecSiteOuter]
  hCD := by simp [aztecSiteOuter]
  not_adj_BA := not_mem_compl_of_faceEdge (Or.inl (by rw [aztecNWEdge_def]; rfl))
  not_adj_AC := not_mem_compl_of_faceEdge (Or.inr (Or.inr (Or.inl (by rw [aztecNEEdge_def]; rfl))))
  not_adj_DB := not_mem_compl_of_faceEdge
    (Or.inr (Or.inl (by rw [aztecSWEdge_def, Sym2.eq_swap]; rfl)))
  not_adj_DC := not_mem_compl_of_faceEdge
    (Or.inr (Or.inr (Or.inr (by rw [aztecSEEdge_def]; rfl))))

private lemma aztecPartSite_outer {n : ℕ} (S : Finset (AztecFace n)) (p₀ : AztecFace n)
    (k : Fin 4) :
    (aztecPartSite S p₀).outer k = Sum.inl (aztecSiteOuter p₀.1 p₀.2 k) := by
  fin_cases k
  · exact SimpleGraph.SpiderSite.outer_zero _
  · exact SimpleGraph.SpiderSite.outer_one _
  · exact SimpleGraph.SpiderSite.outer_two _
  · exact SimpleGraph.SpiderSite.outer_three _

private lemma sym2_inl_eq_iff {α β : Type*} (u v a b : α) :
    (s(Sum.inl u, Sum.inl v) : Sym2 (α ⊕ β)) = s(Sum.inl a, Sum.inl b) ↔ s(u, v) = s(a, b) := by
  simp

private lemma spiderContracted_eq_aztecPartGraph {n : ℕ} (S : Finset (AztecFace n))
    {p₀ : AztecFace n} (hp₀ : p₀ ∉ S) :
    SimpleGraph.spiderContractedGraph (aztecPartSite S p₀) = aztecPartGraph n S Sᶜ := by
  ext x y
  rw [SimpleGraph.spiderContractedGraph_adj]
  rcases x with u | pk <;> rcases y with v | qk
  · rw [aztecPartGraph_adj_inl_inl, aztecPartGraph_adj_inl_inl]
    have e1 : s((aztecPartSite S p₀).B, (aztecPartSite S p₀).A) =
        s(Sum.inl (aztecSiteOuter p₀.1 p₀.2 1), Sum.inl (aztecSiteOuter p₀.1 p₀.2 0)) := rfl
    have e2 : s((aztecPartSite S p₀).A, (aztecPartSite S p₀).C) =
        s(Sum.inl (aztecSiteOuter p₀.1 p₀.2 0), Sum.inl (aztecSiteOuter p₀.1 p₀.2 2)) := rfl
    have e3 : s((aztecPartSite S p₀).D, (aztecPartSite S p₀).B) =
        s(Sum.inl (aztecSiteOuter p₀.1 p₀.2 3), Sum.inl (aztecSiteOuter p₀.1 p₀.2 1)) := rfl
    have e4 : s((aztecPartSite S p₀).D, (aztecPartSite S p₀).C) =
        s(Sum.inl (aztecSiteOuter p₀.1 p₀.2 3), Sum.inl (aztecSiteOuter p₀.1 p₀.2 2)) := rfl
    rw [e1, e2, e3, e4, sym2_inl_eq_iff, sym2_inl_eq_iff, sym2_inl_eq_iff, sym2_inl_eq_iff,
      show s(aztecSiteOuter p₀.1 p₀.2 1, aztecSiteOuter p₀.1 p₀.2 0) = aztecNWEdge p₀.1 p₀.2 by
        rw [aztecNWEdge_def]; rfl,
      show s(aztecSiteOuter p₀.1 p₀.2 0, aztecSiteOuter p₀.1 p₀.2 2) = aztecNEEdge p₀.1 p₀.2 by
        rw [aztecNEEdge_def]; rfl,
      show s(aztecSiteOuter p₀.1 p₀.2 3, aztecSiteOuter p₀.1 p₀.2 1) = aztecSWEdge p₀.1 p₀.2 by
        rw [aztecSWEdge_def, Sym2.eq_swap]; rfl,
      show s(aztecSiteOuter p₀.1 p₀.2 3, aztecSiteOuter p₀.1 p₀.2 2) = aztecSEEdge p₀.1 p₀.2 by
        rw [aztecSEEdge_def]; rfl]
    simp only [Finset.mem_compl, Finset.mem_insert, not_or]
    constructor
    · rintro (⟨p, ⟨_, hp⟩, hfe⟩ | h | h | h | h)
      · exact ⟨p, hp, hfe⟩
      · exact ⟨p₀, hp₀, Or.inl h⟩
      · exact ⟨p₀, hp₀, Or.inr (Or.inr (Or.inl h))⟩
      · exact ⟨p₀, hp₀, Or.inr (Or.inl h)⟩
      · exact ⟨p₀, hp₀, Or.inr (Or.inr (Or.inr h))⟩
    · rintro ⟨p, hp, hfe⟩
      by_cases hEq : p = p₀
      · subst hEq; rcases hfe with h | h | h | h <;> tauto
      · exact Or.inl ⟨p, ⟨hEq, hp⟩, hfe⟩
  · simp [aztecPartGraph, aztecPartSite]
  · simp [aztecPartGraph, aztecPartSite]
  · simp [aztecPartGraph, aztecPartSite]

private lemma spiderContractedWeight_eq_aztecPartWeight {n : ℕ}
    (a b : Fin (n + 1) → Fin (n + 1) → ℝ) (S : Finset (AztecFace n)) (p₀ : AztecFace n)
    (hd : a p₀.1 p₀.2 + b p₀.1 p₀.2 ≠ 0) :
    spiderContractedWeight (aztecPartSite S p₀) (aztecPartWeight a b S)
        (1 / (a p₀.1 p₀.2 + b p₀.1 p₀.2)) (b p₀.1 p₀.2 / (a p₀.1 p₀.2 + b p₀.1 p₀.2))
        (1 / (a p₀.1 p₀.2 + b p₀.1 p₀.2)) (a p₀.1 p₀.2 / (a p₀.1 p₀.2 + b p₀.1 p₀.2)) =
      aztecPartWeight a b S := by
  have hΔ : (1 / (a p₀.1 p₀.2 + b p₀.1 p₀.2)) * (a p₀.1 p₀.2 / (a p₀.1 p₀.2 + b p₀.1 p₀.2)) +
      (b p₀.1 p₀.2 / (a p₀.1 p₀.2 + b p₀.1 p₀.2)) * (1 / (a p₀.1 p₀.2 + b p₀.1 p₀.2)) =
      1 / (a p₀.1 p₀.2 + b p₀.1 p₀.2) := by field_simp
  have hW : ∀ e : Sym2 (AztecVertex (n + 1)),
      aztecPartWeight a b S (Sym2.map Sum.inl e) = aztecStdWeight a b e := fun e ↦ by
    induction e using Sym2.ind with | _ _ _ => rfl
  ext e
  rw [spiderContractedWeight_apply, hΔ]
  split_ifs with h1 h2 h3 h4
  · rw [h1, show s((aztecPartSite S p₀).B, (aztecPartSite S p₀).A) =
      Sym2.map Sum.inl (aztecNWEdge p₀.1 p₀.2) by rw [aztecNWEdge_def]; rfl,
      hW, aztecStdWeight_aztecNWEdge]; field_simp
  · rw [h2, show s((aztecPartSite S p₀).A, (aztecPartSite S p₀).C) =
      Sym2.map Sum.inl (aztecNEEdge p₀.1 p₀.2) by rw [aztecNEEdge_def]; rfl,
      hW, aztecStdWeight_aztecNEEdge]; field_simp
  · rw [h3, show s((aztecPartSite S p₀).D, (aztecPartSite S p₀).B) =
      Sym2.map Sum.inl (aztecSWEdge p₀.1 p₀.2) by rw [aztecSWEdge_def, Sym2.eq_swap]; rfl,
      hW, aztecStdWeight_aztecSWEdge]; field_simp
  · rw [h4, show s((aztecPartSite S p₀).D, (aztecPartSite S p₀).C) =
      Sym2.map Sum.inl (aztecSEEdge p₀.1 p₀.2) by rw [aztecSEEdge_def]; rfl,
      hW, aztecStdWeight_aztecSEEdge]; field_simp
  · rfl

private def aztecPartExpandFun {n : ℕ} (S : Finset (AztecFace n)) (p₀ : AztecFace n) :
    (PartV n S) ⊕ Fin 4 → PartV n (insert p₀ S)
  | Sum.inl (Sum.inl u) => Sum.inl u
  | Sum.inl (Sum.inr (⟨p, hp⟩, k)) => Sum.inr (⟨p, Finset.mem_insert_of_mem hp⟩, k)
  | Sum.inr k => Sum.inr (⟨p₀, Finset.mem_insert_self p₀ S⟩, k)

@[simp] private lemma aztecPartExpandFun_inl_inl {n : ℕ} (S : Finset (AztecFace n))
    (p₀ : AztecFace n) (u : AztecVertex (n + 1)) :
    aztecPartExpandFun S p₀ (Sum.inl (Sum.inl u)) = Sum.inl u := rfl

@[simp] private lemma aztecPartExpandFun_inl_inr {n : ℕ} (S : Finset (AztecFace n))
    (p₀ : AztecFace n) (p : {p : AztecFace n // p ∈ S}) (k : Fin 4) :
    aztecPartExpandFun S p₀ (Sum.inl (Sum.inr (p, k))) =
      Sum.inr (⟨p.1, Finset.mem_insert_of_mem p.2⟩, k) := rfl

@[simp] private lemma aztecPartExpandFun_inr {n : ℕ} (S : Finset (AztecFace n))
    (p₀ : AztecFace n) (k : Fin 4) :
    aztecPartExpandFun S p₀ (Sum.inr k) =
      Sum.inr (⟨p₀, Finset.mem_insert_self p₀ S⟩, k) := rfl

private lemma aztecPartExpandFun_adj {n : ℕ} (S : Finset (AztecFace n)) {p₀ : AztecFace n}
    (hp₀ : p₀ ∉ S) (x y : (PartV n S) ⊕ Fin 4) :
    (aztecPartGraph n (insert p₀ S) (insert p₀ S)ᶜ).Adj
        (aztecPartExpandFun S p₀ x) (aztecPartExpandFun S p₀ y) ↔
      (SimpleGraph.spiderExpandedGraph (aztecPartSite S p₀)).Adj x y := by
  rcases x with (u | ⟨⟨p, hp⟩, k₁⟩) | k₁ <;> rcases y with (v | ⟨⟨q, hq⟩, k₂⟩) | k₂
  · rw [SimpleGraph.spiderExpandedGraph_adj_inl_inl]; exact Iff.rfl
  · rw [SimpleGraph.spiderExpandedGraph_adj_inl_inl]; exact Iff.rfl
  · rw [SimpleGraph.spiderExpandedGraph_adj_inl_inr, aztecPartExpandFun_inl_inl,
      aztecPartExpandFun_inr, aztecPartGraph_adj_inl_inr, aztecPartSite_outer, Sum.inl.injEq]
  · rw [SimpleGraph.spiderExpandedGraph_adj_inl_inl]; exact Iff.rfl
  · rw [SimpleGraph.spiderExpandedGraph_adj_inl_inl, aztecPartExpandFun_inl_inr,
      aztecPartExpandFun_inl_inr, aztecPartGraph_adj_inr_inr, aztecPartGraph_adj_inr_inr,
      Subtype.mk.injEq, Subtype.mk.injEq]
  · have hne : p ≠ p₀ := fun h ↦ hp₀ (h ▸ hp)
    rw [SimpleGraph.spiderExpandedGraph_adj_inl_inr, aztecPartExpandFun_inl_inr,
      aztecPartExpandFun_inr, aztecPartGraph_adj_inr_inr, aztecPartSite_outer]; simp [hne]
  · rw [SimpleGraph.spiderExpandedGraph_adj_inr_inl, aztecPartExpandFun_inr,
      aztecPartExpandFun_inl_inl, aztecPartGraph_adj_inr_inl, aztecPartSite_outer, Sum.inl.injEq]
  · have hne : p₀ ≠ q := fun h ↦ hp₀ (h.symm ▸ hq)
    rw [SimpleGraph.spiderExpandedGraph_adj_inr_inl, aztecPartExpandFun_inr,
      aztecPartExpandFun_inl_inr, aztecPartGraph_adj_inr_inr, aztecPartSite_outer]; simp [hne]
  · rw [SimpleGraph.spiderExpandedGraph_adj_inr_inr, aztecPartExpandFun_inr,
      aztecPartExpandFun_inr, aztecPartGraph_adj_inr_inr]; simp [aztecInnerAdj]

private def aztecPartExpandIso {n : ℕ} (S : Finset (AztecFace n)) {p₀ : AztecFace n}
    (hp₀ : p₀ ∉ S) :
    SimpleGraph.spiderExpandedGraph (aztecPartSite S p₀) ≃g
      aztecPartGraph n (insert p₀ S) (insert p₀ S)ᶜ where
  toFun := aztecPartExpandFun S p₀
  invFun
    | Sum.inl u => Sum.inl (Sum.inl u)
    | Sum.inr (⟨p, hp⟩, k) =>
      if h : p = p₀ then Sum.inr k
      else Sum.inl (Sum.inr (⟨p, (Finset.mem_insert.mp hp).resolve_left h⟩, k))
  left_inv x := by
    rcases x with (u | ⟨⟨p, hp⟩, k⟩) | k
    · rfl
    · have hne : p ≠ p₀ := fun h ↦ hp₀ (h ▸ hp); simp [hne]
    · simp
  right_inv y := by
    rcases y with u | ⟨⟨p, hp⟩, k⟩
    · rfl
    · by_cases h : p = p₀ <;> [subst h; skip] <;> simp [*]
  map_rel_iff' {x y} := aztecPartExpandFun_adj S hp₀ x y

private lemma aztecPartGraph_step {n : ℕ} (a b : Fin (n + 1) → Fin (n + 1) → ℝ)
    (S : Finset (AztecFace n)) {p₀ : AztecFace n} (hp₀ : p₀ ∉ S)
    (hd : a p₀.1 p₀.2 + b p₀.1 p₀.2 ≠ 0) :
    dimerPartitionFn (aztecPartGraph n S Sᶜ) (aztecPartWeight a b S) =
      (a p₀.1 p₀.2 + b p₀.1 p₀.2) *
        dimerPartitionFn (aztecPartGraph n (insert p₀ S) (insert p₀ S)ᶜ)
          (aztecPartWeight a b (insert p₀ S)) := by
  let d := a p₀.1 p₀.2 + b p₀.1 p₀.2
  have hΔ : (1 / d) * (a p₀.1 p₀.2 / d) + (b p₀.1 p₀.2 / d) * (1 / d) = 1 / d := by
    dsimp only [d]; field_simp
  have hΔ₂ : ((1 / d) * (a p₀.1 p₀.2 / d) + (b p₀.1 p₀.2 / d) * (1 / d)) * (a p₀.1 p₀.2 / d) +
      (b p₀.1 p₀.2 / d) * ((1 / d) * (a p₀.1 p₀.2 / d) + (b p₀.1 p₀.2 / d) * (1 / d)) ≠ 0 := by
    rw [hΔ, hΔ]; exact one_div_ne_zero hd
  have hsp := dimerPartitionFn_spiderExpanded (aztecPartSite S p₀) (aztecPartWeight a b S) hΔ₂
  rw [hΔ, spiderContracted_eq_aztecPartGraph S hp₀,
    spiderContractedWeight_eq_aztecPartWeight a b S p₀ hd] at hsp
  have hiso := dimerPartitionFn_iso (aztecPartExpandIso S hp₀) (aztecPartWeight a b (insert p₀ S))
  have hcongr :
      dimerPartitionFn (SimpleGraph.spiderExpandedGraph (aztecPartSite S p₀))
          (fun e ↦ aztecPartWeight a b (insert p₀ S) (Sym2.map (aztecPartExpandIso S hp₀) e)) =
        dimerPartitionFn (SimpleGraph.spiderExpandedGraph (aztecPartSite S p₀))
          (spiderExpandedWeight (aztecPartSite S p₀) (aztecPartWeight a b S)
            (1 / d) (b p₀.1 p₀.2 / d) (1 / d) (a p₀.1 p₀.2 / d)) := by
    refine dimerPartitionFn_congr _ fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ x y =>
      rcases x with (u | ⟨⟨p, hp⟩, k₁⟩) | k₁ <;> rcases y with (v | ⟨⟨q, hq⟩, k₂⟩) | k₂
      · rw [Sym2.map_mk, spiderExpandedWeight_inl_inl]; rfl
      · rw [Sym2.map_mk, spiderExpandedWeight_inl_inl]; rfl
      · rw [Sym2.map_mk, spiderExpandedWeight_inl_inr]; rfl
      · rw [Sym2.map_mk, spiderExpandedWeight_inl_inl]; rfl
      · rw [Sym2.map_mk, spiderExpandedWeight_inl_inl]
        change (if (⟨p, Finset.mem_insert_of_mem hp⟩ : {r // r ∈ insert p₀ S}) =
              ⟨q, Finset.mem_insert_of_mem hq⟩ then aztecInnerWeight a b p k₁ k₂ else 0) =
          if (⟨p, hp⟩ : {r // r ∈ S}) = ⟨q, hq⟩ then aztecInnerWeight a b p k₁ k₂ else 0
        simp
      · have hadj := (SimpleGraph.spiderExpandedGraph (aztecPartSite S p₀)).mem_edgeSet.mp he
        rw [SimpleGraph.spiderExpandedGraph_adj_inl_inr] at hadj
        simp [aztecPartSite_outer] at hadj
      · rw [Sym2.map_mk, spiderExpandedWeight_inr_inl]; rfl
      · have hadj := (SimpleGraph.spiderExpandedGraph (aztecPartSite S p₀)).mem_edgeSet.mp he
        rw [SimpleGraph.spiderExpandedGraph_adj_inr_inl] at hadj
        simp [aztecPartSite_outer] at hadj
      · rw [Sym2.map_mk, spiderExpandedWeight_def]
        change (if (⟨p₀, Finset.mem_insert_self p₀ S⟩ : {r // r ∈ insert p₀ S}) =
              ⟨p₀, Finset.mem_insert_self p₀ S⟩ then aztecInnerWeight a b p₀ k₁ k₂ else 0) = _
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        fin_cases k₁ <;> fin_cases k₂ <;> simp [aztecInnerWeight, d]
  rw [hiso, hcongr, hsp]; dsimp only [d]; field_simp

private lemma aztecPartGraph_induction {n : ℕ} (a b : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hsum : ∀ i j : Fin (n + 1), a i j + b i j ≠ 0) (S : Finset (AztecFace n)) :
    dimerPartitionFn (aztecPartGraph n ∅ Finset.univ) (aztecPartWeight a b ∅) =
      (∏ p ∈ S, (a p.1 p.2 + b p.1 p.2)) *
        dimerPartitionFn (aztecPartGraph n S Sᶜ) (aztecPartWeight a b S) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p₀ S hp₀ ih =>
    rw [Finset.prod_insert hp₀, mul_comm (a p₀.1 p₀.2 + b p₀.1 p₀.2), mul_assoc,
      ← aztecPartGraph_step a b S hp₀ (hsum p₀.1 p₀.2), ih]

private def aztecFullExpGraph (n : ℕ) : SimpleGraph (AztecFullV n) where
  Adj x y :=
    match x, y with
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl u, Sum.inr (p, k) | Sum.inr (p, k), Sum.inl u => u = aztecSiteOuter p.1 p.2 k
    | Sum.inr (p, k₁), Sum.inr (q, k₂) => p = q ∧ aztecInnerAdj k₁ k₂
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> try exact h
    exact ⟨h.1.symm, by simpa [aztecInnerAdj, Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl _ => exact h
    | inr pk => rcases pk with ⟨_, k⟩; have hk := h.2; fin_cases k <;> simp [aztecInnerAdj] at hk⟩

private lemma aztecFullExpGraph_adj_inl_inl {n : ℕ} (u v : AztecVertex (n + 1)) :
    (aztecFullExpGraph n).Adj (Sum.inl u) (Sum.inl v) ↔ False := Iff.rfl

private lemma aztecFullExpGraph_adj_inl_inr {n : ℕ} (u : AztecVertex (n + 1))
    (x : AztecInner n) :
    (aztecFullExpGraph n).Adj (Sum.inl u) (Sum.inr x) ↔
      u = aztecSiteOuter x.1.1 x.1.2 x.2 := Iff.rfl

private lemma aztecFullExpGraph_adj_inr_inl {n : ℕ} (x : AztecInner n)
    (u : AztecVertex (n + 1)) :
    (aztecFullExpGraph n).Adj (Sum.inr x) (Sum.inl u) ↔
      u = aztecSiteOuter x.1.1 x.1.2 x.2 := Iff.rfl

private lemma aztecFullExpGraph_adj_inr_inr {n : ℕ} (x y : AztecInner n) :
    (aztecFullExpGraph n).Adj (Sum.inr x) (Sum.inr y) ↔
      x.1 = y.1 ∧ aztecInnerAdj x.2 y.2 := Iff.rfl

private noncomputable def aztecFullExpWeight {n : ℕ} (a b : Fin (n + 1) → Fin (n + 1) → ℝ) :
    Sym2 (AztecFullV n) → ℝ :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | Sum.inl _, Sum.inl _ | Sum.inl _, Sum.inr _ | Sum.inr _, Sum.inl _ => 1
    | Sum.inr (p, k₁), Sum.inr (q, k₂) =>
      if p = q then aztecInnerWeight a b p k₁ k₂ else 0,
    fun x y ↦ by
      dsimp only
      cases x with
      | inl _ => cases y <;> rfl
      | inr pk =>
        cases y with
        | inl _ => rfl
        | inr qk =>
          rcases pk with ⟨p, k₁⟩; rcases qk with ⟨q, k₂⟩
          by_cases h : p = q <;> [subst h; skip] <;> simp [*, aztecInnerWeight_symm, Ne.symm]⟩

private def aztecEmptyIso (n : ℕ) :
    aztecGraph (n + 1) ≃g aztecPartGraph n ∅ Finset.univ where
  toFun := Sum.inl
  invFun | Sum.inl u => u | Sum.inr (⟨_, hp⟩, _) => absurd hp (Finset.notMem_empty _)
  left_inv _ := rfl
  right_inv x := by rcases x with u | ⟨⟨_, hp⟩,
    _⟩ <;> [rfl; exact absurd hp (Finset.notMem_empty _)]
  map_rel_iff' {u v} := by
    change (∃ p ∈ (Finset.univ : Finset (AztecFace n)), aztecFaceEdge p s(u, v)) ↔
      (aztecGraph (n + 1)).Adj u v
    rw [← (aztecGraph (n + 1)).mem_edgeSet, mem_aztecGraph_edgeSet_iff]
    simp only [Finset.mem_univ, true_and, aztecFaceEdge, Prod.exists, exists_or]

private def aztecUnivIso (n : ℕ) :
    aztecFullExpGraph n ≃g aztecPartGraph n Finset.univ (Finset.univ : Finset (AztecFace n))ᶜ where
  toFun | Sum.inl u => Sum.inl u | Sum.inr (p, k) => Sum.inr (⟨p, Finset.mem_univ p⟩, k)
  invFun | Sum.inl u => Sum.inl u | Sum.inr (p, k) => Sum.inr (p.1, k)
  left_inv x := by rcases x with u | ⟨p, k⟩ <;> rfl
  right_inv y := by rcases y with u | ⟨⟨p, _⟩, k⟩ <;> rfl
  map_rel_iff' {x y} := by
    rcases x with u | ⟨p, k₁⟩ <;> rcases y with v | ⟨q, k₂⟩ <;>
      simp [aztecFullExpGraph, aztecPartGraph]

private lemma aztecPartitionFn_eq_prod_fullExp {n : ℕ} (a b : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hsum : ∀ i j : Fin (n + 1), a i j + b i j ≠ 0) :
    aztecPartitionFn (n + 1) a b =
      (∏ p : AztecFace n, (a p.1 p.2 + b p.1 p.2)) *
        dimerPartitionFn (aztecFullExpGraph n) (aztecFullExpWeight a b) := by
  rw [aztecPartitionFn_def]
  have h0 : dimerPartitionFn (aztecPartGraph n ∅ Finset.univ) (aztecPartWeight a b ∅) =
      dimerPartitionFn (aztecGraph (n + 1)) (aztecStdWeight a b) := by
    rw [dimerPartitionFn_iso (aztecEmptyIso n)]
    exact dimerPartitionFn_congr _ fun e _ ↦ by induction e using Sym2.ind with | _ _ _ => rfl
  have h1 : dimerPartitionFn (aztecPartGraph n Finset.univ (Finset.univ : Finset (AztecFace n))ᶜ)
        (aztecPartWeight a b Finset.univ) =
      dimerPartitionFn (aztecFullExpGraph n) (aztecFullExpWeight a b) := by
    rw [dimerPartitionFn_iso (aztecUnivIso n)]
    refine dimerPartitionFn_congr _ fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ x y =>
      rcases x with u | ⟨p, k₁⟩ <;> rcases y with v | ⟨q, k₂⟩
      · exact False.elim ((aztecFullExpGraph n).mem_edgeSet.mp he)
      · rfl
      · rfl
      · change (if (⟨p, Finset.mem_univ p⟩ : {r // r ∈ Finset.univ}) =
              ⟨q, Finset.mem_univ q⟩ then aztecInnerWeight a b p k₁ k₂ else 0) =
          if p = q then aztecInnerWeight a b p k₁ k₂ else 0
        simp
  rw [← h0, aztecPartGraph_induction a b hsum Finset.univ, h1]

/-! #### Step 2: Contraction and pendant-removal bijection from `aztecFullExpGraph n` to
`aztecGraph n` -/

private def innerProj {n : ℕ} : AztecInner n → Option (AztecVertex n)
  | ((i, j), 0) => if _ : 0 < j.val then some (.black i ⟨j.val - 1, by omega⟩) else none
  | ((i, j), 1) => if _ : 0 < i.val then some (.white ⟨i.val - 1, by omega⟩ j) else none
  | ((i, j), 2) => if h : i.val < n then some (.white ⟨i.val, h⟩ j) else none
  | ((i, j), 3) => if h : j.val < n then some (.black i ⟨j.val, h⟩) else none

private def origOf {n : ℕ} : AztecVertex n → AztecVertex (n + 1)
  | .black i j => .white i j.castSucc.succ
  | .white i j => .black i.castSucc.succ j

private def innerA {n : ℕ} : AztecVertex n → AztecInner n
  | .black i j => ((i, j.castSucc), 3)
  | .white i j => ((i.castSucc, j), 2)

private def innerB {n : ℕ} : AztecVertex n → AztecInner n
  | .black i j => ((i, j.succ), 0)
  | .white i j => ((i.succ, j), 1)

private lemma innerA_ne_innerB {n : ℕ} (v : AztecVertex n) : innerA v ≠ innerB v := by
  cases v <;> simp [innerA, innerB]

private lemma innerProj_innerA {n : ℕ} (v : AztecVertex n) : innerProj (innerA v) = some v := by
  cases v with
  | black i j => simp [innerProj, innerA, j.isLt]
  | white i j => simp [innerProj, innerA, i.isLt]

private lemma innerProj_innerB {n : ℕ} (v : AztecVertex n) : innerProj (innerB v) = some v := by
  cases v with
  | black i j => simp [innerProj, innerB]
  | white i j => simp [innerProj, innerB]

private lemma innerProj_eq_some_iff {n : ℕ} (x : AztecInner n) (v : AztecVertex n) :
    innerProj x = some v ↔ x = innerA v ∨ x = innerB v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ innerProj_innerA v)
    (fun h ↦ h ▸ innerProj_innerB v)⟩
  rcases x with ⟨⟨i, j⟩, k⟩
  fin_cases k <;> simp only [innerProj] at h
  · split_ifs at h with hj
    · obtain rfl := Option.some.inj h; right
      exact Prod.ext (Prod.ext rfl (Fin.ext (by simp [innerB]; omega))) rfl
  · split_ifs at h with hi
    · obtain rfl := Option.some.inj h; right
      exact Prod.ext (Prod.ext (Fin.ext (by simp [innerB]; omega)) rfl) rfl
  · split_ifs at h with hi
    · obtain rfl := Option.some.inj h; left; rfl
  · split_ifs at h with hj
    · obtain rfl := Option.some.inj h; left; rfl

private lemma siteOuter_eq_origOf_iff {n : ℕ} (x : AztecInner n) (v : AztecVertex n) :
    aztecSiteOuter x.1.1 x.1.2 x.2 = origOf v ↔ x = innerA v ∨ x = innerB v := by
  rcases x with ⟨⟨i, j⟩, k⟩
  cases v with
  | black i' j' =>
    fin_cases k
    · simp only [aztecSiteOuter, origOf, innerA, innerB, AztecVertex.white.injEq, Prod.mk.injEq]
      refine ⟨fun ⟨rfl, hj⟩ ↦ Or.inr ⟨⟨rfl, Fin.ext ?_⟩, rfl⟩,
        fun h ↦ h.elim (fun h ↦ absurd h.2 (by decide)) (fun ⟨⟨rfl, h⟩, _⟩ ↦ ⟨rfl, ?_⟩)⟩
      · have h0 := congrArg Fin.val hj; simp only [Fin.val_succ] at h0; exact h0
      · simp only [Fin.ext_iff, Fin.val_succ] at h ⊢; exact h
    · simp [aztecSiteOuter, origOf, innerA, innerB]
    · simp [aztecSiteOuter, origOf, innerA, innerB]
    · simp only [aztecSiteOuter, origOf, innerA, innerB, AztecVertex.white.injEq, Prod.mk.injEq]
      refine ⟨fun ⟨rfl, hj⟩ ↦ Or.inl ⟨⟨rfl, Fin.ext ?_⟩, rfl⟩,
        fun h ↦ h.elim (fun ⟨⟨rfl, h⟩, _⟩ ↦ ⟨rfl, ?_⟩) (fun h ↦ absurd h.2 (by decide))⟩
      · have h0 := congrArg Fin.val hj
        simp only [Fin.val_succ, Fin.val_castSucc] at h0; exact Nat.succ.inj h0
      · simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h ⊢; omega
  | white i' j' =>
    fin_cases k
    · simp [aztecSiteOuter, origOf, innerA, innerB]
    · simp only [aztecSiteOuter, origOf, innerA, innerB, AztecVertex.black.injEq, Prod.mk.injEq]
      refine ⟨fun ⟨hi, rfl⟩ ↦ Or.inr ⟨⟨Fin.ext ?_, rfl⟩, rfl⟩,
        fun h ↦ h.elim (fun h ↦ absurd h.2 (by decide)) (fun ⟨⟨h, rfl⟩, _⟩ ↦ ⟨?_, rfl⟩)⟩
      · have h0 := congrArg Fin.val hi; simp only [Fin.val_succ] at h0; exact h0
      · simp only [Fin.ext_iff, Fin.val_succ] at h ⊢; exact h
    · simp only [aztecSiteOuter, origOf, innerA, innerB, AztecVertex.black.injEq, Prod.mk.injEq]
      refine ⟨fun ⟨hi, rfl⟩ ↦ Or.inl ⟨⟨Fin.ext ?_, rfl⟩, rfl⟩,
        fun h ↦ h.elim (fun ⟨⟨h, rfl⟩, _⟩ ↦ ⟨?_, rfl⟩) (fun h ↦ absurd h.2 (by decide))⟩
      · have h0 := congrArg Fin.val hi
        simp only [Fin.val_succ, Fin.val_castSucc] at h0; exact Nat.succ.inj h0
      · simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h ⊢; omega
    · simp [aztecSiteOuter, origOf, innerA, innerB]

private lemma siteOuter_unique_of_innerProj_none {n : ℕ} {x y : AztecInner n}
    (hx : innerProj x = none)
    (h : aztecSiteOuter y.1.1 y.1.2 y.2 = aztecSiteOuter x.1.1 x.1.2 x.2) : y = x := by
  rcases x with ⟨⟨i, j⟩, k⟩; rcases y with ⟨⟨i', j'⟩, k'⟩
  fin_cases k <;> fin_cases k' <;>
    simp only [innerProj, aztecSiteOuter, dite_eq_right_iff, reduceCtorEq, imp_false,
      not_lt, Nat.le_zero, AztecVertex.white.injEq, AztecVertex.black.injEq] at hx h
  · obtain ⟨rfl, hj⟩ := h
    have hEq := congrArg Fin.val hj; simp only [Fin.val_castSucc] at hEq
    exact Prod.ext (Prod.ext rfl (Fin.ext hEq)) rfl
  · have hEq := congrArg Fin.val h.2; simp only [Fin.val_succ, Fin.val_castSucc] at hEq; omega
  · obtain ⟨hi, rfl⟩ := h
    have hEq := congrArg Fin.val hi; simp only [Fin.val_castSucc] at hEq
    exact Prod.ext (Prod.ext (Fin.ext hEq) rfl) rfl
  · have hEq := congrArg Fin.val h.1; simp only [Fin.val_succ, Fin.val_castSucc] at hEq; omega
  · have hEq := congrArg Fin.val h.1; simp only [Fin.val_castSucc, Fin.val_succ] at hEq; omega
  · obtain ⟨hi, rfl⟩ := h
    have hiEq := congrArg Fin.val hi; simp only [Fin.val_succ] at hiEq
    exact Prod.ext (Prod.ext (Fin.ext (Nat.succ.inj hiEq)) rfl) rfl
  · have hEq := congrArg Fin.val h.2; simp only [Fin.val_castSucc, Fin.val_succ] at hEq; omega
  · obtain ⟨rfl, hj⟩ := h
    have hjEq := congrArg Fin.val hj; simp only [Fin.val_succ] at hjEq
    exact Prod.ext (Prod.ext rfl (Fin.ext (Nat.succ.inj hjEq))) rfl

private lemma orig_dichotomy {n : ℕ} (u : AztecVertex (n + 1)) :
    (∃ v : AztecVertex n, u = origOf v) ∨
      (∃ x : AztecInner n, innerProj x = none ∧ u = aztecSiteOuter x.1.1 x.1.2 x.2) := by
  cases u with
  | black i j =>
    by_cases h0 : i.val = 0
    · exact Or.inr ⟨((⟨0, Nat.zero_lt_succ n⟩, j), 1), by simp [innerProj],
        by simp only [aztecSiteOuter]; congr 1; apply Fin.ext; simp [h0]⟩
    · by_cases htop : i.val = n + 1
      · exact Or.inr ⟨((⟨n, Nat.lt_succ_self n⟩, j), 2), by simp [innerProj],
          by simp only [aztecSiteOuter]; congr 1; apply Fin.ext; simp [htop]⟩
      · exact Or.inl ⟨.white ⟨i.val - 1, by omega⟩ j,
          by simp only [origOf]; congr 1; apply Fin.ext; dsimp; omega⟩
  | white i j =>
    by_cases h0 : j.val = 0
    · exact Or.inr ⟨((i, ⟨0, Nat.zero_lt_succ n⟩), 0), by simp [innerProj],
        by simp only [aztecSiteOuter]; congr 1; apply Fin.ext; simp [h0]⟩
    · by_cases htop : j.val = n + 1
      · exact Or.inr ⟨((i, ⟨n, Nat.lt_succ_self n⟩), 3), by simp [innerProj],
          by simp only [aztecSiteOuter]; congr 1; apply Fin.ext; simp [htop]⟩
      · exact Or.inl ⟨.black i ⟨j.val - 1, by omega⟩,
          by simp only [origOf]; congr 1; apply Fin.ext; dsimp; omega⟩

private lemma boundary_leg_mem {n : ℕ} (M : (aztecFullExpGraph n).PerfectMatching)
    {x : AztecInner n} (hx : innerProj x = none) :
    s(Sum.inl (aztecSiteOuter x.1.1 x.1.2 x.2), Sum.inr x) ∈ M.edges := by
  refine mem_edges_of_pendant (G := aztecFullExpGraph n) ?_ M
  intro y hy
  cases y with
  | inl _ => exact False.elim ((aztecFullExpGraph_adj_inl_inl _ _).mp hy)
  | inr z =>
    exact congrArg Sum.inr (siteOuter_unique_of_innerProj_none hx
      ((aztecFullExpGraph_adj_inl_inr _ _).mp hy).symm)

private def liftPair {n : ℕ} : AztecVertex n → AztecVertex n → Sym2 (AztecFullV n)
  | .black i j, .white i' j' | .white i' j', .black i j =>
    s(Sum.inr ((i, j'), if j'.val = j.val then 3 else 0),
      Sum.inr ((i, j'), if i.val = i'.val then 2 else 1))
  | .black _ _, .black _ _ | .white _ _, .white _ _ =>
    s(Sum.inl (.black 0 0), Sum.inl (.black 0 0))

private def liftEdge {n : ℕ} : Sym2 (AztecVertex n) → Sym2 (AztecFullV n) :=
  Sym2.lift ⟨liftPair, fun u v ↦ by cases u <;> cases v <;> rfl⟩

private lemma liftEdge_aztecNWEdge {n : ℕ} (i j : Fin n) :
    liftEdge (aztecNWEdge i j) =
      s(Sum.inr ((i.castSucc, j.castSucc), 3), Sum.inr ((i.castSucc, j.castSucc), 2)) := by
  rw [aztecNWEdge_def, liftEdge]; simp [liftPair]

private lemma liftEdge_aztecSWEdge {n : ℕ} (i j : Fin n) :
    liftEdge (aztecSWEdge i j) =
      s(Sum.inr ((i.castSucc, j.succ), 0), Sum.inr ((i.castSucc, j.succ), 2)) := by
  rw [aztecSWEdge_def, liftEdge]; simp [liftPair]

private lemma liftEdge_aztecNEEdge {n : ℕ} (i j : Fin n) :
    liftEdge (aztecNEEdge i j) =
      s(Sum.inr ((i.succ, j.castSucc), 3), Sum.inr ((i.succ, j.castSucc), 1)) := by
  rw [aztecNEEdge_def, liftEdge]; simp [liftPair]

private lemma liftEdge_aztecSEEdge {n : ℕ} (i j : Fin n) :
    liftEdge (aztecSEEdge i j) =
      s(Sum.inr ((i.succ, j.succ), 0), Sum.inr ((i.succ, j.succ), 1)) := by
  rw [aztecSEEdge_def, liftEdge]; simp [liftPair]

private lemma liftEdge_mem_edgeSet {n : ℕ} {e : Sym2 (AztecVertex n)}
    (he : e ∈ (aztecGraph n).edgeSet) :
    liftEdge e ∈ (aztecFullExpGraph n).edgeSet := by
  rcases (mem_aztecGraph_edgeSet_iff e).mp he with
    ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · rw [liftEdge_aztecNWEdge]; exact ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩
  · rw [liftEdge_aztecSWEdge]; exact ⟨rfl, Or.inr (Or.inl rfl)⟩
  · rw [liftEdge_aztecNEEdge]; exact ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  · rw [liftEdge_aztecSEEdge]; exact ⟨rfl, Or.inl Sym2.eq_swap⟩

private lemma liftEdge_proj {n : ℕ} {e : Sym2 (AztecVertex n)}
    (he : e ∈ (aztecGraph n).edgeSet) :
    ∃ x y : AztecInner n, liftEdge e = s(Sum.inr x, Sum.inr y) ∧
      ∃ u v : AztecVertex n, innerProj x = some u ∧ innerProj y = some v ∧ e = s(u, v) := by
  rcases (mem_aztecGraph_edgeSet_iff e).mp he with
    ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · exact ⟨_, _, liftEdge_aztecNWEdge i j, .black i.castSucc j, .white i j.castSucc,
      innerProj_innerA (.black i.castSucc j), innerProj_innerA (.white i j.castSucc),
      aztecNWEdge_def i j⟩
  · exact ⟨_, _, liftEdge_aztecSWEdge i j, .black i.castSucc j, .white i j.succ,
      innerProj_innerB (.black i.castSucc j), innerProj_innerA (.white i j.succ),
      aztecSWEdge_def i j⟩
  · exact ⟨_, _, liftEdge_aztecNEEdge i j, .black i.succ j, .white i j.castSucc,
      innerProj_innerA (.black i.succ j), innerProj_innerB (.white i j.castSucc),
      by rw [aztecNEEdge_def, Sym2.eq_swap]⟩
  · exact ⟨_, _, liftEdge_aztecSEEdge i j, .black i.succ j, .white i j.succ,
      innerProj_innerB (.black i.succ j), innerProj_innerB (.white i j.succ),
      by rw [aztecSEEdge_def, Sym2.eq_swap]⟩

private lemma liftEdge_injOn (n : ℕ) : Set.InjOn (liftEdge (n := n)) (aztecGraph n).edgeSet := by
  intro e₁ he₁ e₂ he₂ hEq
  obtain ⟨x₁, y₁, h₁, u₁, v₁, hx₁, hy₁, rfl⟩ := liftEdge_proj he₁
  obtain ⟨x₂, y₂, h₂, u₂, v₂, hx₂, hy₂, rfl⟩ := liftEdge_proj he₂
  rw [h₁, h₂, Sym2.eq_iff] at hEq
  rcases hEq with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · obtain rfl := Sum.inr.inj hx; obtain rfl := Sum.inr.inj hy
    rw [Option.some.inj (hx₁.symm.trans hx₂), Option.some.inj (hy₁.symm.trans hy₂)]
  · obtain rfl := Sum.inr.inj hx; obtain rfl := Sum.inr.inj hy
    rw [Option.some.inj (hx₁.symm.trans hy₂), Option.some.inj (hy₁.symm.trans hx₂), Sym2.eq_swap]

private lemma inner_edge_eq_liftEdge_aux {n : ℕ} (i j : Fin (n + 1)) {k₁ k₂ : Fin 4}
    {u v : AztecVertex n}
    (hcase : (k₁ = 1 ∧ k₂ = 0) ∨ (k₁ = 0 ∧ k₂ = 2) ∨ (k₁ = 3 ∧ k₂ = 1) ∨ (k₁ = 3 ∧ k₂ = 2))
    (hu : innerProj ((i, j), k₁) = some u) (hv : innerProj ((i, j), k₂) = some v) :
    s(u, v) ∈ (aztecGraph n).edgeSet ∧
      liftEdge s(u, v) = s(Sum.inr ((i, j), k₁), Sum.inr ((i, j), k₂)) := by
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    dsimp only [innerProj] at hu hv
  · split_ifs at hu with hi; split_ifs at hv with hj
    obtain rfl := Option.some.inj hu; obtain rfl := Option.some.inj hv
    let i' : Fin n := ⟨i.val - 1, by omega⟩; let j' : Fin n := ⟨j.val - 1, by omega⟩
    have hi' : i = i'.succ := Fin.ext (by dsimp [i']; omega)
    have hj' : j = j'.succ := Fin.ext (by dsimp [j']; omega)
    have hse : s(AztecVertex.white i' j, AztecVertex.black i j') = aztecSEEdge i' j' := by
      rw [aztecSEEdge_def, hi', hj']
    exact ⟨hse ▸ aztecSEEdge_mem_edgeSet i' j',
      by rw [hse, liftEdge_aztecSEEdge, ← hi', ← hj', Sym2.eq_swap]⟩
  · split_ifs at hu with hj; split_ifs at hv with hi
    obtain rfl := Option.some.inj hu; obtain rfl := Option.some.inj hv
    let i' : Fin n := ⟨i.val, hi⟩; let j' : Fin n := ⟨j.val - 1, by omega⟩
    have hj' : j = j'.succ := Fin.ext (by dsimp [j']; omega)
    have hsw : s(AztecVertex.black i j', AztecVertex.white i' j) = aztecSWEdge i' j' := by
      rw [aztecSWEdge_def, show i = i'.castSucc from Fin.ext rfl, hj']
    exact ⟨hsw ▸ aztecSWEdge_mem_edgeSet i' j',
      by rw [hsw, liftEdge_aztecSWEdge, ← show i = i'.castSucc from Fin.ext rfl, ← hj']⟩
  · split_ifs at hu with hj; split_ifs at hv with hi
    obtain rfl := Option.some.inj hu; obtain rfl := Option.some.inj hv
    let i' : Fin n := ⟨i.val - 1, by omega⟩; let j' : Fin n := ⟨j.val, hj⟩
    have hi' : i = i'.succ := Fin.ext (by dsimp [i']; omega)
    have hne : s(AztecVertex.black i j', AztecVertex.white i' j) = aztecNEEdge i' j' := by
      rw [aztecNEEdge_def, Sym2.eq_swap, hi', show j = j'.castSucc from Fin.ext rfl]
    exact ⟨hne ▸ aztecNEEdge_mem_edgeSet i' j',
      by rw [hne, liftEdge_aztecNEEdge, ← hi', ← show j = j'.castSucc from Fin.ext rfl]⟩
  · split_ifs at hu with hj; split_ifs at hv with hi
    obtain rfl := Option.some.inj hu; obtain rfl := Option.some.inj hv
    let i' : Fin n := ⟨i.val, hi⟩; let j' : Fin n := ⟨j.val, hj⟩
    have hnw : s(AztecVertex.black i j', AztecVertex.white i' j) = aztecNWEdge i' j' := by
      rw [aztecNWEdge_def, show i = i'.castSucc from Fin.ext rfl,
        show j = j'.castSucc from Fin.ext rfl]
    exact ⟨hnw ▸ aztecNWEdge_mem_edgeSet i' j',
      by rw [hnw, liftEdge_aztecNWEdge, ← show i = i'.castSucc from Fin.ext rfl,
        ← show j = j'.castSucc from Fin.ext rfl]⟩

private lemma inner_edge_eq_liftEdge {n : ℕ} {x y : AztecInner n} {u v : AztecVertex n}
    (hadj : (aztecFullExpGraph n).Adj (Sum.inr x) (Sum.inr y))
    (hx : innerProj x = some u) (hy : innerProj y = some v) :
    s(u, v) ∈ (aztecGraph n).edgeSet ∧ liftEdge s(u, v) = s(Sum.inr x, Sum.inr y) := by
  rcases x with ⟨⟨i, j⟩, k₁⟩; rcases y with ⟨⟨i', j'⟩, k₂⟩
  rcases (aztecFullExpGraph_adj_inr_inr _ _).mp hadj with ⟨hp, hk⟩
  rcases hp with ⟨rfl, rfl⟩
  rcases hk with h | h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first
    | exact inner_edge_eq_liftEdge_aux i j (by tauto) hx hy
    | simpa [Sym2.eq_swap] using inner_edge_eq_liftEdge_aux i j (by tauto) hy hx

private def aztecLegEdge {n : ℕ} (x : AztecInner n) : Sym2 (AztecFullV n) :=
  s(Sum.inl (aztecSiteOuter x.1.1 x.1.2 x.2), Sum.inr x)

private lemma mem_aztecLegEdge_iff {n : ℕ} (x : AztecInner n) (z : AztecFullV n) :
    z ∈ aztecLegEdge x ↔ z = Sum.inl (aztecSiteOuter x.1.1 x.1.2 x.2) ∨ z = Sum.inr x :=
  Sym2.mem_iff

private lemma aztecLegEdge_ne_liftEdge {n : ℕ} (x : AztecInner n) {e : Sym2 (AztecVertex n)}
    (he : e ∈ (aztecGraph n).edgeSet) :
    aztecLegEdge x ≠ liftEdge e := by
  obtain ⟨y, z, h, _⟩ := liftEdge_proj he
  rw [aztecLegEdge, h, ne_eq, Sym2.eq_iff]; simp

private lemma aztecFullExpGraph_inr_partner_eq_liftEdge {n : ℕ}
    (M : (aztecFullExpGraph n).PerfectMatching) {x y : AztecInner n}
    (hxy : s(Sum.inr x, Sum.inr y) ∈ M.edges) :
    ∃ u v : AztecVertex n, s(u, v) ∈ (aztecGraph n).edgeSet ∧
      liftEdge s(u, v) = s(Sum.inr x, Sum.inr y) := by
  cases hpx : innerProj x with
  | none =>
    have hEq := M.eq_of_mem_of_mem (boundary_leg_mem M hpx) hxy
      (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
    rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h Sum.inl_ne_inr
  | some u =>
    cases hpy : innerProj y with
    | none =>
      have hEq := M.eq_of_mem_of_mem (boundary_leg_mem M hpy) hxy
        (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
      rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h Sum.inl_ne_inr
    | some v =>
      exact ⟨u, v, inner_edge_eq_liftEdge (M.adj_of_mem hxy) hpx hpy⟩

private noncomputable def aztecExpMatchingEquiv (n : ℕ) :
    (aztecFullExpGraph n).PerfectMatching ≃ (aztecGraph n).PerfectMatching := by
  classical
  let toEdges (M : (aztecFullExpGraph n).PerfectMatching) : Finset (Sym2 (AztecVertex n)) :=
    Finset.univ.filter fun e ↦ e ∈ (aztecGraph n).edgeSet ∧ liftEdge e ∈ M.edges
  let invEdges (M' : (aztecGraph n).PerfectMatching) : Finset (Sym2 (AztecFullV n)) :=
    M'.edges.image liftEdge ∪
      (Finset.univ.filter fun x : AztecInner n ↦
        ∀ e ∈ M'.edges, Sum.inr x ∉ liftEdge e).image aztecLegEdge
  have hmem_lift_iff : ∀ {e : Sym2 (AztecVertex n)}, e ∈ (aztecGraph n).edgeSet →
      ∀ {x : AztecInner n}, Sum.inr x ∈ liftEdge e → ∃ v ∈ e, innerProj x = some v := by
    intro e he x hx; obtain ⟨a, b, hEq, u, v, ha, hb, rfl⟩ := liftEdge_proj he
    rw [hEq, Sym2.mem_iff] at hx
    rcases hx with hx | hx
    · exact ⟨u, Sym2.mem_mk_left _ _, Sum.inr.inj hx ▸ ha⟩
    · exact ⟨v, Sym2.mem_mk_right _ _, Sum.inr.inj hx ▸ hb⟩
  have hnot_inl_lift : ∀ {e : Sym2 (AztecVertex n)}, e ∈ (aztecGraph n).edgeSet →
      ∀ (u : AztecVertex (n + 1)), Sum.inl u ∉ liftEdge e := by
    intro e he u hu; obtain ⟨a, b, hEq, _⟩ := liftEdge_proj he
    rw [hEq, Sym2.mem_iff] at hu; rcases hu with h | h <;> exact Sum.inl_ne_inr h
  have hcov_one : ∀ {e : Sym2 (AztecVertex n)}, e ∈ (aztecGraph n).edgeSet →
      ∀ {v : AztecVertex n}, v ∈ e →
      (Sum.inr (innerA v) ∈ liftEdge e ∧ Sum.inr (innerB v) ∉ liftEdge e) ∨
      (Sum.inr (innerB v) ∈ liftEdge e ∧ Sum.inr (innerA v) ∉ liftEdge e) := by
    intro e he v hv; obtain ⟨a, b, hEq, u₁, u₂, ha, hb, heEq⟩ := liftEdge_proj he
    have hne : u₁ ≠ u₂ := by rw [heEq] at he; exact ((aztecGraph n).mem_edgeSet.mp he).ne
    have hpair : ∀ {x y : AztecInner n} {w : AztecVertex n},
        s(Sum.inr x, Sum.inr y) = liftEdge e →
        innerProj x = some v → innerProj y = some w → v ≠ w →
        (Sum.inr (innerA v) ∈ liftEdge e ∧ Sum.inr (innerB v) ∉ liftEdge e) ∨
        (Sum.inr (innerB v) ∈ liftEdge e ∧ Sum.inr (innerA v) ∉ liftEdge e) := by
      intro x y w hxy hx hy hvw
      have hyA : y ≠ innerA v := by
        rintro rfl; exact hvw (Option.some.inj ((innerProj_innerA v).symm.trans hy))
      have hyB : y ≠ innerB v := by
        rintro rfl; exact hvw (Option.some.inj ((innerProj_innerB v).symm.trans hy))
      rcases (innerProj_eq_some_iff x v).mp hx with rfl | rfl
      · exact Or.inl ⟨hxy ▸ Sym2.mem_mk_left _ _, fun hm ↦ by
          rw [← hxy, Sym2.mem_iff] at hm
          exact hm.elim (fun h ↦ innerA_ne_innerB v (Sum.inr.inj h).symm)
            (fun h ↦ hyB (Sum.inr.inj h).symm)⟩
      · exact Or.inr ⟨hxy ▸ Sym2.mem_mk_left _ _, fun hm ↦ by
          rw [← hxy, Sym2.mem_iff] at hm
          exact hm.elim (fun h ↦ innerA_ne_innerB v (Sum.inr.inj h))
            (fun h ↦ hyA (Sum.inr.inj h).symm)⟩
    rw [heEq, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact hpair hEq.symm ha hb hne
    · exact hpair (Sym2.eq_swap.trans hEq.symm) hb ha hne.symm
  have hpartner_orig : ∀ (M : (aztecFullExpGraph n).PerfectMatching) (v : AztecVertex n),
      ∃ x₀, s(Sum.inl (origOf v), Sum.inr x₀) ∈ M.edges ∧
        (x₀ = innerA v ∨ x₀ = innerB v) := by
    intro M v; obtain ⟨y, hyM, _⟩ := M.existsUnique_partner (Sum.inl (origOf v))
    cases y with
    | inl _ => exact False.elim ((aztecFullExpGraph_adj_inl_inl _ _).mp (M.adj_of_mem hyM))
    | inr x => exact ⟨x, hyM, (siteOuter_eq_origOf_iff x v).mp
        ((aztecFullExpGraph_adj_inl_inr _ _).mp (M.adj_of_mem hyM)).symm⟩
  refine
    { toFun := fun M ↦
        { edges := toEdges M
          isPerfectMatching := by
            rw [SimpleGraph.isPerfectMatchingSet_iff]
            refine ⟨⟨fun e he ↦ (Finset.mem_filter.mp he).2.1, ?_⟩, ?_⟩
            · intro e₁ he₁ e₂ he₂ hne; rw [Set.disjoint_left]; intro v hv₁ hv₂
              have h1 := (Finset.mem_filter.mp he₁).2; have h2 := (Finset.mem_filter.mp he₂).2
              obtain ⟨x₀, hyM, hx₀⟩ := hpartner_orig M v
              have hnot_cov : ∀ {e : Sym2 (AztecVertex n)}, e ∈ (aztecGraph n).edgeSet →
                  liftEdge e ∈ M.edges → Sum.inr x₀ ∉ liftEdge e := fun he hM hx ↦
                hnot_inl_lift he (origOf v)
                  (M.eq_of_mem_of_mem hyM hM (Sym2.mem_mk_right _ _) hx ▸ Sym2.mem_mk_left _ _)
              have hsame : ∃ x, Sum.inr x ∈ liftEdge e₁ ∧ Sum.inr x ∈ liftEdge e₂ := by
                rcases hx₀ with rfl | rfl
                · rcases hcov_one h1.1 hv₁ with ⟨hA, _⟩ | ⟨hB, _⟩
                  · exact absurd hA (hnot_cov h1.1 h1.2)
                  · rcases hcov_one h2.1 hv₂ with ⟨hA2, _⟩ | ⟨hB2, _⟩
                    · exact absurd hA2 (hnot_cov h2.1 h2.2)
                    · exact ⟨innerB v, hB, hB2⟩
                · rcases hcov_one h1.1 hv₁ with ⟨hA, _⟩ | ⟨hB, _⟩
                  · rcases hcov_one h2.1 hv₂ with ⟨hA2, _⟩ | ⟨hB2, _⟩
                    · exact ⟨innerA v, hA, hA2⟩
                    · exact absurd hB2 (hnot_cov h2.1 h2.2)
                  · exact absurd hB (hnot_cov h1.1 h1.2)
              obtain ⟨x, hx₁, hx₂⟩ := hsame
              exact hne (liftEdge_injOn n h1.1 h2.1 (M.eq_of_mem_of_mem h1.2 h2.2 hx₁ hx₂))
            · intro v; obtain ⟨x₀, hyM, hx₀⟩ := hpartner_orig M v
              let x₁ : AztecInner n := if x₀ = innerA v then innerB v else innerA v
              have hx₁_ne : x₁ ≠ x₀ := by
                dsimp only [x₁]; rcases hx₀ with rfl | rfl <;>
                  simp [innerA_ne_innerB v, (innerA_ne_innerB v).symm]
              have hx₁_outer : aztecSiteOuter x₁.1.1 x₁.1.2 x₁.2 = origOf v := by
                rw [siteOuter_eq_origOf_iff]; dsimp only [x₁]; split_ifs <;> tauto
              obtain ⟨z, hzM, _⟩ := M.existsUnique_partner (Sum.inr x₁)
              cases z with
              | inl u =>
                have hu : u = origOf v :=
                  ((aztecFullExpGraph_adj_inr_inl x₁ u).mp (M.adj_of_mem hzM)).trans hx₁_outer
                subst hu
                have hEq := M.eq_of_mem_of_mem hyM hzM (Sym2.mem_mk_left _ _)
                  (Sym2.mem_mk_right _ _)
                rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨_, h⟩
                · exact absurd h Sum.inl_ne_inr
                · exact absurd (Sum.inr.inj h).symm hx₁_ne
              | inr x₂ =>
                obtain ⟨u, w, hedg, hlift⟩ := aztecFullExpGraph_inr_partner_eq_liftEdge M hzM
                have hx₁_proj : innerProj x₁ = some v := by
                  rw [innerProj_eq_some_iff]; dsimp only [x₁]; split_ifs <;> tauto
                obtain ⟨v', hv'e, hpv'⟩ := hmem_lift_iff hedg (hlift ▸ Sym2.mem_mk_left _ _)
                obtain rfl : v' = v := Option.some.inj (hpv'.symm.trans hx₁_proj)
                exact ⟨s(u, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hedg, hlift ▸ hzM⟩,
                  hv'e⟩ }
      invFun := fun M' ↦
        { edges := invEdges M'
          isPerfectMatching := by
            rw [SimpleGraph.isPerfectMatchingSet_iff]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · intro e he
              simp only [invEdges, Finset.coe_union, Finset.coe_image, Set.mem_union,
                Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he
              rcases he with ⟨f, hf, rfl⟩ | ⟨_, _, rfl⟩
              · exact liftEdge_mem_edgeSet (M'.mem_edgeSet hf)
              · exact rfl
            · intro e₁ he₁ e₂ he₂ hne; rw [Set.disjoint_left]; intro z hz₁ hz₂
              simp only [invEdges, Finset.coe_union, Finset.coe_image, Set.mem_union,
                Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
                true_and] at he₁ he₂
              rcases he₁ with ⟨f₁, hf₁, rfl⟩ | ⟨x₁, hx₁, rfl⟩ <;>
                rcases he₂ with ⟨f₂, hf₂, rfl⟩ | ⟨x₂, hx₂, rfl⟩
              · cases z with
                | inl u => exact hnot_inl_lift (M'.mem_edgeSet hf₁) u hz₁
                | inr x =>
                  obtain ⟨v₁, hv₁, hp₁⟩ := hmem_lift_iff (M'.mem_edgeSet hf₁) hz₁
                  obtain ⟨v₂, hv₂, hp₂⟩ := hmem_lift_iff (M'.mem_edgeSet hf₂) hz₂
                  obtain rfl : v₁ = v₂ := Option.some.inj (hp₁.symm.trans hp₂)
                  exact hne (congrArg liftEdge (M'.eq_of_mem_of_mem hf₁ hf₂ hv₁ hv₂))
              · cases z with
                | inl u => exact hnot_inl_lift (M'.mem_edgeSet hf₁) u hz₁
                | inr x =>
                  rcases (mem_aztecLegEdge_iff x₂ (Sum.inr x)).mp hz₂ with h | h
                  · exact Sum.inr_ne_inl h
                  · exact hx₂ f₁ hf₁ (Sum.inr.inj h ▸ hz₁)
              · cases z with
                | inl u => exact hnot_inl_lift (M'.mem_edgeSet hf₂) u hz₂
                | inr x =>
                  rcases (mem_aztecLegEdge_iff x₁ (Sum.inr x)).mp hz₁ with h | h
                  · exact Sum.inr_ne_inl h
                  · exact hx₁ f₂ hf₂ (Sum.inr.inj h ▸ hz₂)
              · cases z with
                | inl u =>
                  have hu₁ : u = aztecSiteOuter x₁.1.1 x₁.1.2 x₁.2 :=
                    ((mem_aztecLegEdge_iff x₁ (Sum.inl u)).mp hz₁).elim
                      Sum.inl.inj (fun h ↦ absurd h Sum.inl_ne_inr)
                  have hu₂ : u = aztecSiteOuter x₂.1.1 x₂.1.2 x₂.2 :=
                    ((mem_aztecLegEdge_iff x₂ (Sum.inl u)).mp hz₂).elim
                      Sum.inl.inj (fun h ↦ absurd h Sum.inl_ne_inr)
                  rcases orig_dichotomy u with ⟨v, rfl⟩ | ⟨x₀, hx₀, rfl⟩
                  · have h₁ := (siteOuter_eq_origOf_iff x₁ v).mp hu₁.symm
                    have h₂ := (siteOuter_eq_origOf_iff x₂ v).mp hu₂.symm
                    obtain ⟨e₀, ⟨he₀, hve₀⟩, _⟩ := M'.existsUnique_edge_mem v
                    rcases hcov_one (M'.mem_edgeSet he₀) hve₀ with ⟨hA, _⟩ | ⟨hB, _⟩
                    · exact hne (by
                        rw [h₁.resolve_left (fun h ↦ hx₁ e₀ he₀ (h ▸ hA)),
                          h₂.resolve_left (fun h ↦ hx₂ e₀ he₀ (h ▸ hA))])
                    · exact hne (by
                        rw [h₁.resolve_right (fun h ↦ hx₁ e₀ he₀ (h ▸ hB)),
                          h₂.resolve_right (fun h ↦ hx₂ e₀ he₀ (h ▸ hB))])
                  · exact hne (by
                      rw [siteOuter_unique_of_innerProj_none hx₀ hu₁.symm,
                        siteOuter_unique_of_innerProj_none hx₀ hu₂.symm])
                | inr x =>
                  have h₁ : x = x₁ := ((mem_aztecLegEdge_iff x₁ (Sum.inr x)).mp hz₁).elim
                    (fun h ↦ absurd h Sum.inr_ne_inl) Sum.inr.inj
                  have h₂ : x = x₂ := ((mem_aztecLegEdge_iff x₂ (Sum.inr x)).mp hz₂).elim
                    (fun h ↦ absurd h Sum.inr_ne_inl) Sum.inr.inj
                  exact hne (by rw [← h₁, ← h₂])
            · intro z
              cases z with
              | inl u =>
                rcases orig_dichotomy u with ⟨v, rfl⟩ | ⟨x₀, hx₀, rfl⟩
                · obtain ⟨e₀, ⟨he₀, hve₀⟩, huniq⟩ := M'.existsUnique_edge_mem v
                  have hleg : ∀ {x : AztecInner n}, innerProj x = some v →
                      Sum.inr x ∉ liftEdge e₀ →
                      aztecSiteOuter x.1.1 x.1.2 x.2 = origOf v →
                      ∃ e ∈ invEdges M', Sum.inl (origOf v) ∈ e := by
                    intro x hpx hxnot hxo
                    refine ⟨aztecLegEdge x, Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        fun e he hin ↦ ?_⟩, rfl⟩), hxo ▸ Sym2.mem_mk_left _ _⟩
                    obtain ⟨w, hwe, hpw⟩ := hmem_lift_iff (M'.mem_edgeSet he) hin
                    obtain rfl : w = v := Option.some.inj (hpw.symm.trans hpx)
                    exact hxnot (huniq e ⟨he, hwe⟩ ▸ hin)
                  rcases hcov_one (M'.mem_edgeSet he₀) hve₀ with ⟨_, hBnot⟩ | ⟨_, hAnot⟩
                  · exact hleg (innerProj_innerB v) hBnot
                      ((siteOuter_eq_origOf_iff (innerB v) v).mpr (Or.inr rfl))
                  · exact hleg (innerProj_innerA v) hAnot
                      ((siteOuter_eq_origOf_iff (innerA v) v).mpr (Or.inl rfl))
                · refine ⟨aztecLegEdge x₀, Finset.mem_union_right _ (Finset.mem_image.mpr
                    ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he hin ↦ ?_⟩, rfl⟩),
                    Sym2.mem_mk_left _ _⟩
                  obtain ⟨w, _, hpw⟩ := hmem_lift_iff (M'.mem_edgeSet he) hin
                  exact absurd (hx₀.symm.trans hpw) (by simp)
              | inr x =>
                by_cases h : ∃ e ∈ M'.edges, Sum.inr x ∈ liftEdge e
                · obtain ⟨e, he, hxe⟩ := h
                  exact ⟨liftEdge e, Finset.mem_union_left _ (Finset.mem_image_of_mem _ he), hxe⟩
                · push Not at h
                  exact ⟨aztecLegEdge x, Finset.mem_union_right _ (Finset.mem_image.mpr
                    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩),
                    Sym2.mem_mk_right _ _⟩ }
      left_inv := fun M ↦ by
        apply SimpleGraph.PerfectMatching.ext; ext e
        simp only [invEdges, toEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (⟨f, ⟨_, hfM⟩, rfl⟩ | ⟨x, hx, rfl⟩)
          · exact hfM
          · obtain ⟨z, hzM, _⟩ := M.existsUnique_partner (Sum.inr x)
            cases z with
            | inl u =>
              have hu := (aztecFullExpGraph_adj_inr_inl x u).mp (M.adj_of_mem hzM)
              subst hu; rwa [aztecLegEdge, Sym2.eq_swap]
            | inr y =>
              obtain ⟨u, v, hedg, hlift⟩ := aztecFullExpGraph_inr_partner_eq_liftEdge M hzM
              exact absurd (hlift ▸ Sym2.mem_mk_left _ _) (hx s(u, v) ⟨hedg, hlift ▸ hzM⟩)
        · intro heM
          induction e using Sym2.ind with
          | _ a b =>
            rcases a with u | x <;> rcases b with v | y
            · exact False.elim ((aztecFullExpGraph_adj_inl_inl u v).mp (M.adj_of_mem heM))
            · have hu := (aztecFullExpGraph_adj_inl_inr u y).mp (M.adj_of_mem heM)
              subst hu
              exact Or.inr ⟨y, fun f ⟨hfG, hfM⟩ hyin ↦ aztecLegEdge_ne_liftEdge y hfG
                (M.eq_of_mem_of_mem heM hfM (Sym2.mem_mk_right _ _) hyin), rfl⟩
            · have hu := (aztecFullExpGraph_adj_inr_inl x v).mp (M.adj_of_mem heM)
              subst hu
              refine Or.inr ⟨x, fun f ⟨hfG, hfM⟩ hxin ↦ aztecLegEdge_ne_liftEdge x hfG ?_,
                by rw [aztecLegEdge, Sym2.eq_swap]⟩
              have hEq := M.eq_of_mem_of_mem heM hfM (Sym2.mem_mk_left _ _) hxin
              rwa [Sym2.eq_swap] at hEq
            · obtain ⟨u, v, hedg, hlift⟩ := aztecFullExpGraph_inr_partner_eq_liftEdge M heM
              exact Or.inl ⟨s(u, v), ⟨hedg, hlift ▸ heM⟩, hlift⟩
      right_inv := fun M' ↦ by
        apply SimpleGraph.PerfectMatching.ext; ext e
        simp only [toEdges, invEdges, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨heG, ⟨f, hf, hEq⟩ | ⟨x, _, hEq⟩⟩
          · exact liftEdge_injOn n (M'.mem_edgeSet hf) heG hEq ▸ hf
          · exact absurd hEq (aztecLegEdge_ne_liftEdge x heG)
        · intro heM'; exact ⟨M'.mem_edgeSet heM', Or.inl ⟨e, heM', rfl⟩⟩ }

private lemma dimerPartitionFn_fullExp_eq_preWeight {n : ℕ}
    (a b : Fin (n + 1) → Fin (n + 1) → ℝ) :
    dimerPartitionFn (aztecFullExpGraph n) (aztecFullExpWeight a b) =
      dimerPartitionFn (aztecGraph n) (fun e ↦ aztecFullExpWeight a b (liftEdge e)) := by
  classical
  rw [dimerPartitionFn_def, dimerPartitionFn_def]
  refine Fintype.sum_equiv (aztecExpMatchingEquiv n) _ _ fun M ↦ ?_
  set M' := aztecExpMatchingEquiv n M
  rw [show M = (aztecExpMatchingEquiv n).symm M' from
      ((aztecExpMatchingEquiv n).symm_apply_apply M).symm,
    dimerWeight_def, dimerWeight_def]
  change ∏ e ∈ M'.edges.image liftEdge ∪
      (Finset.univ.filter fun x : AztecInner n ↦
        ∀ f ∈ M'.edges, Sum.inr x ∉ liftEdge f).image aztecLegEdge,
      aztecFullExpWeight a b e = ∏ e ∈ M'.edges, aztecFullExpWeight a b (liftEdge e)
  have hdisj : Disjoint (M'.edges.image liftEdge)
      ((Finset.univ.filter fun x : AztecInner n ↦
        ∀ f ∈ M'.edges, Sum.inr x ∉ liftEdge f).image aztecLegEdge) := by
    rw [Finset.disjoint_left]; intro e he₁ he₂
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he₁; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp he₂
    exact aztecLegEdge_ne_liftEdge x (M'.mem_edgeSet hf) hx
  have hlegs : ∏ e ∈ (Finset.univ.filter fun x : AztecInner n ↦
      ∀ f ∈ M'.edges, Sum.inr x ∉ liftEdge f).image aztecLegEdge,
      aztecFullExpWeight a b e = 1 :=
    Finset.prod_eq_one fun e he ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he; rfl
  rw [Finset.prod_union hdisj, hlegs, mul_one]
  exact Finset.prod_image fun e₁ he₁ e₂ he₂ hEq ↦
    liftEdge_injOn n (M'.mem_edgeSet he₁) (M'.mem_edgeSet he₂) hEq

/-! #### Step 3: Gauge transformation and exact partition function recurrence -/

private def aztecDownGauge {n : ℕ} (a b : Fin (n + 1) → Fin (n + 1) → ℝ) :
    AztecVertex n → ℝ
  | .black _ _ => 1
  | .white i j => a i.succ j + b i.succ j

private lemma prod_aztecDownGauge {n : ℕ} (a b : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∏ v : AztecVertex n, aztecDownGauge a b v =
      ∏ i : Fin n, ∏ j : Fin (n + 1), (a i.succ j + b i.succ j) := by
  rw [Fintype.prod_equiv (aztecVertexEquiv n) _
    (fun x ↦ aztecDownGauge a b ((aztecVertexEquiv n).symm x)) (fun v ↦ by simp),
    Fintype.prod_sum_type, Finset.prod_eq_one fun p _ ↦ by rw [aztecVertexEquiv_symm_inl]; rfl,
    one_mul, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [aztecVertexEquiv_symm_inr]; rfl

private lemma gaugeWeight_preWeight_eq_downshuffle {n : ℕ}
    (a b : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hsum : ∀ i j : Fin (n + 1), a i j + b i j ≠ 0)
    {e : Sym2 (AztecVertex n)} (he : e ∈ (aztecGraph n).edgeSet) :
    gaugeWeight (fun f ↦ aztecFullExpWeight a b (liftEdge f)) (aztecDownGauge a b) e =
      aztecStdWeight (aztecDownshuffleA a b) (aztecDownshuffleB a b) e := by
  have h32 : (s(3, 2) : Sym2 (Fin 4)) ≠ s(1, 0) ∧ (s(3, 2) : Sym2 (Fin 4)) ≠ s(0, 2) ∧
      (s(3, 2) : Sym2 (Fin 4)) ≠ s(3, 1) := by decide
  have h02 : (s(0, 2) : Sym2 (Fin 4)) ≠ s(1, 0) := by decide
  have h31 : (s(3, 1) : Sym2 (Fin 4)) ≠ s(1, 0) ∧ (s(3, 1) : Sym2 (Fin 4)) ≠ s(0, 2) := by
    decide
  rcases (mem_aztecGraph_edgeSet_iff e).mp he with
    ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · rw [aztecNWEdge_def, gaugeWeight_mk, ← aztecNWEdge_def, liftEdge_aztecNWEdge,
      aztecStdWeight_aztecNWEdge, aztecDownshuffleA_apply]
    change 1 * (a i.succ j.castSucc + b i.succ j.castSucc) *
        (if (i.castSucc, j.castSucc) = (i.castSucc, j.castSucc) then
          aztecInnerWeight a b (i.castSucc, j.castSucc) 3 2 else 0) = _
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), aztecInnerWeight,
      ite_eq_right_iff.mpr (fun h ↦ absurd h h32.1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h32.2.1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h32.2.2), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    ring
  · rw [aztecSWEdge_def, gaugeWeight_mk, ← aztecSWEdge_def, liftEdge_aztecSWEdge,
      aztecStdWeight_aztecSWEdge, aztecDownshuffleB_apply]
    change 1 * (a i.succ j.succ + b i.succ j.succ) *
        (if (i.castSucc, j.succ) = (i.castSucc, j.succ) then
          aztecInnerWeight a b (i.castSucc, j.succ) 0 2 else 0) = _
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), aztecInnerWeight,
      ite_eq_right_iff.mpr (fun h ↦ absurd h h02), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; ring
  · rw [aztecNEEdge_def, gaugeWeight_mk, ← aztecNEEdge_def, liftEdge_aztecNEEdge,
      aztecStdWeight_aztecNEEdge]
    change (a i.succ j.castSucc + b i.succ j.castSucc) * 1 *
        (if (i.succ, j.castSucc) = (i.succ, j.castSucc) then
          aztecInnerWeight a b (i.succ, j.castSucc) 3 1 else 0) = 1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), aztecInnerWeight,
      ite_eq_right_iff.mpr (fun h ↦ absurd h h31.1), ite_eq_right_iff.mpr (fun h ↦ absurd h h31.2),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hd := hsum i.succ j.castSucc; field_simp
  · rw [aztecSEEdge_def, gaugeWeight_mk, ← aztecSEEdge_def, liftEdge_aztecSEEdge,
      aztecStdWeight_aztecSEEdge]
    change (a i.succ j.succ + b i.succ j.succ) * 1 *
        (if (i.succ, j.succ) = (i.succ, j.succ) then
          aztecInnerWeight a b (i.succ, j.succ) 0 1 else 0) = 1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), aztecInnerWeight,
      ite_eq_left_iff.mpr (fun h ↦ absurd Sym2.eq_swap h)]
    have hd := hsum i.succ j.succ; field_simp

/-- Exact Aztec diamond domino-shuffling partition function recurrence: under nonzero face weight
sums `a i j + b i j ≠ 0`, the size-`(n + 1)` partition function equals the product of the top-row
weight sums times the size-`n` partition function with downshuffled weights. -/
theorem aztecPartitionFn_succ (n : ℕ) {a b : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hsum : ∀ i j : Fin (n + 1), a i j + b i j ≠ 0) :
    aztecPartitionFn (n + 1) a b =
      (∏ j : Fin (n + 1), (a 0 j + b 0 j)) *
        aztecPartitionFn n (aztecDownshuffleA a b) (aztecDownshuffleB a b) := by
  have h1 := aztecPartitionFn_eq_prod_fullExp a b hsum
  have h2 := dimerPartitionFn_fullExp_eq_preWeight a b
  have h3 : aztecPartitionFn n (aztecDownshuffleA a b) (aztecDownshuffleB a b) =
      (∏ i : Fin n, ∏ j : Fin (n + 1), (a i.succ j + b i.succ j)) *
        dimerPartitionFn (aztecGraph n) (fun e ↦ aztecFullExpWeight a b (liftEdge e)) := by
    rw [aztecPartitionFn_def, ← dimerPartitionFn_congr (aztecGraph n)
      (fun e he ↦ gaugeWeight_preWeight_eq_downshuffle a b hsum he),
      dimerPartitionFn_gaugeWeight, prod_aztecDownGauge]
  have hprod : ∏ p : AztecFace n, (a p.1 p.2 + b p.1 p.2) =
      (∏ j : Fin (n + 1), (a 0 j + b 0 j)) *
        (∏ i : Fin n, ∏ j : Fin (n + 1), (a i.succ j + b i.succ j)) := by
    rw [Fintype.prod_prod_type, Fin.prod_univ_succ]
  rw [h1, h2, hprod, mul_assoc, ← h3]

/-- Iterated Aztec diamond partition function recurrence across `k` finite downshuffle steps from
size `n + k` to size `n` under strictly positive weights. -/
theorem aztecPartitionFn_eq_prod_downshuffleIter (n : ℕ) :
    ∀ (k : ℕ)
      {ab : (Fin (n + k) → Fin (n + k) → ℝ) × (Fin (n + k) → Fin (n + k) → ℝ)},
      (∀ i j, 0 < ab.1 i j) → (∀ i j, 0 < ab.2 i j) →
      aztecPartitionFn (n + k) ab.1 ab.2 =
        aztecDownshuffleProdFactor n k ab *
          aztecPartitionFn n (aztecDownshuffleIter n k ab).1 (aztecDownshuffleIter n k ab).2
  | 0, ab, _, _ => by simp
  | k + 1, ab, ha, hb => by
    have hsum : ∀ i j : Fin (n + k + 1), ab.1 i j + ab.2 i j ≠ 0 :=
      fun i j ↦ (add_pos (ha i j) (hb i j)).ne'
    have hstep := aztecDownshuffleStep_pos ha hb
    change aztecPartitionFn ((n + k) + 1) ab.1 ab.2 = _
    rw [aztecPartitionFn_succ (n + k) hsum, ← aztecDownshuffleStep_fst ab,
      ← aztecDownshuffleStep_snd ab, aztecPartitionFn_eq_prod_downshuffleIter n k hstep.1 hstep.2,
      aztecDownshuffleProdFactor_succ, aztecDownshuffleIter_succ, mul_assoc]

/-- Complete evaluation of the Aztec diamond partition function as the cumulative downshuffle
row-sum prefactor down to size `0`. -/
theorem aztecPartitionFn_eq_downshuffleProdFactor_zero (n : ℕ)
    {ab : (Fin (0 + n) → Fin (0 + n) → ℝ) × (Fin (0 + n) → Fin (0 + n) → ℝ)}
    (ha : ∀ i j, 0 < ab.1 i j) (hb : ∀ i j, 0 < ab.2 i j) :
    aztecPartitionFn (0 + n) ab.1 ab.2 = aztecDownshuffleProdFactor 0 n ab := by
  rw [aztecPartitionFn_eq_prod_downshuffleIter 0 n ha hb, aztecPartitionFn_zero, mul_one]

end PartitionFunctionRecurrence

section Witnesses

/-- Concrete partition function witness: the uniformly weighted size-`2` Aztec diamond has
`8` perfect matchings (`2^(2·3/2) = 8`). -/
theorem aztecPartitionFn_two_const_one :
    aztecPartitionFn 2 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ 1) = 8 := by
  have h2 : (1 : ℝ) + 1 ≠ 0 := (add_pos zero_lt_one zero_lt_one).ne'
  rw [aztecPartitionFn_succ 1 (fun _ _ ↦ h2)]
  have hA : aztecDownshuffleA (fun _ _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) = fun _ _ ↦ 1 := by
    funext i j; rw [aztecDownshuffleA_apply]; field_simp
  have hB : aztecDownshuffleB (fun _ _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) = fun _ _ ↦ 1 := by
    funext i j; rw [aztecDownshuffleB_apply]; field_simp
  rw [hA, hB, aztecPartitionFn_one, Fin.prod_univ_two]; ring

/-- Concrete level-dynamics witness: the constant all-ones weight pair is a fixed point of
`aztecFullLevel` at every integer level `n : ℤ`. -/
theorem aztecFullLevel_const_one (n : ℤ) :
    aztecFullLevel n (fun _ _ ↦ (1 : ℝ), fun _ _ ↦ 1) = (fun _ _ ↦ 1, fun _ _ ↦ 1) := by
  have h2 : (1 : ℝ) + 1 ≠ 0 := (add_pos zero_lt_one zero_lt_one).ne'
  have hup : aztecFullUpshuffle (fun _ _ ↦ (1 : ℝ), fun _ _ ↦ 1) = (fun _ _ ↦ 1, fun _ _ ↦ 1) :=
    Prod.ext (funext fun _ ↦ funext fun _ ↦ by rw [aztecFullUpshuffle_fst_apply]; field_simp)
      (funext fun _ ↦ funext fun _ ↦ by rw [aztecFullUpshuffle_snd_apply]; field_simp)
  have hdn : aztecFullDownshuffle (fun _ _ ↦ (1 : ℝ), fun _ _ ↦ 1) = (fun _ _ ↦ 1, fun _ _ ↦ 1) :=
    Prod.ext (funext fun _ ↦ funext fun _ ↦ by rw [aztecFullDownshuffle_fst_apply]; field_simp)
      (funext fun _ ↦ funext fun _ ↦ by rw [aztecFullDownshuffle_snd_apply]; field_simp)
  rw [aztecFullLevel_def]; split_ifs
  · exact Function.iterate_fixed hup _
  · exact Function.iterate_fixed hdn _

end Witnesses

end ProbabilityTheory
