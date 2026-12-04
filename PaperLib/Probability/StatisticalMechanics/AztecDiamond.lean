/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.StatisticalMechanics.DimerModel
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.MeasureTheory.Measure.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Aztec Diamond Dimer Model, Turning Points, Slices, and Shuffle Weight Recursions

This module formalizes the rotated Aztec diamond bipartite graph, its standard four-edge-type
dimer model, boundary turning points, vertical and horizontal matching slices, column scaling
invariance, and finite and full-plane domino-shuffling weight recursions using standard Lean
axioms.

## Main declarations

* `SimpleGraph.AztecVertex`, `SimpleGraph.card_aztecVertex`, `SimpleGraph.aztecGraph`,
  `SimpleGraph.aztecNWEdge`, `SimpleGraph.aztecSWEdge`, `SimpleGraph.aztecNEEdge`,
  `SimpleGraph.aztecSEEdge`, `SimpleGraph.mem_aztecGraph_edgeSet_iff`,
  `SimpleGraph.aztecCanonicalMatching`.
* `ProbabilityTheory.aztecStdWeight`, `ProbabilityTheory.aztecPartitionFn`,
  `ProbabilityTheory.aztecPartitionFn_zero`, `ProbabilityTheory.aztecPartitionFn_one`,
  `ProbabilityTheory.aztecDimerProb`, `ProbabilityTheory.aztecDimerMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_aztecDimerMeasure`.
* `ProbabilityTheory.aztecTurningNorth`, `ProbabilityTheory.aztecTurningEast`,
  `ProbabilityTheory.aztecTurningSouth`, `ProbabilityTheory.aztecTurningWest`,
  `ProbabilityTheory.aztecVerticalSlice`, `ProbabilityTheory.card_aztecVerticalSlice`,
  `ProbabilityTheory.aztecVerticalSlice_zero`, `ProbabilityTheory.aztecVerticalSlice_last`,
  `ProbabilityTheory.aztecHorizontalSlice`, `ProbabilityTheory.card_aztecHorizontalSlice`,
  `ProbabilityTheory.aztecHorizontalSlice_zero`, `ProbabilityTheory.aztecHorizontalSlice_last`.
* `ProbabilityTheory.dimerWeight_aztecStdWeight_colScale`,
  `ProbabilityTheory.aztecPartitionFn_colScale`, `ProbabilityTheory.aztecDimerProb_colScale`,
  `ProbabilityTheory.aztecDimerMeasure_colScale`.
* `ProbabilityTheory.aztecDownshuffleA`, `ProbabilityTheory.aztecDownshuffleB`,
  `ProbabilityTheory.aztecFullDownshuffle`, `ProbabilityTheory.aztecFullUpshuffle`,
  `ProbabilityTheory.aztecFullUpshuffle_downshuffle`,
  `ProbabilityTheory.aztecFullDownshuffle_upshuffle`.
-/

public section

open scoped BigOperators
open MeasureTheory

namespace SimpleGraph

section AztecGraph

/-- Vertices of the rotated Aztec diamond bipartite graph of size `n`.
A black vertex `black i j` lies in column `i ∈ {0, …, n}` (left to right) and row
`j ∈ {0, …, n - 1}` (top to bottom), corresponding to `(2i, 2(n - j))`.
A white vertex `white i j` lies in column `i ∈ {0, …, n - 1}` (left to right) and row
`j ∈ {0, …, n}` (top to bottom), corresponding to `(2i + 1, 2(n - j) + 1)`. -/
inductive AztecVertex (n : ℕ) : Type
  | black (i : Fin (n + 1)) (j : Fin n)
  | white (i : Fin n) (j : Fin (n + 1))
  deriving DecidableEq

/-- Explicit equivalence between `AztecVertex n` and
`(Fin (n + 1) × Fin n) ⊕ (Fin n × Fin (n + 1))`. -/
def aztecVertexEquiv (n : ℕ) :
    AztecVertex n ≃ (Fin (n + 1) × Fin n) ⊕ (Fin n × Fin (n + 1)) where
  toFun | .black i j => Sum.inl (i, j) | .white i j => Sum.inr (i, j)
  invFun | Sum.inl (i, j) => .black i j | Sum.inr (i, j) => .white i j
  left_inv | .black _ _ => rfl | .white _ _ => rfl
  right_inv | Sum.inl (_, _) => rfl | Sum.inr (_, _) => rfl

/-- Evaluation of `aztecVertexEquiv` on black vertices. -/
@[simp] theorem aztecVertexEquiv_black (n : ℕ) (i : Fin (n + 1)) (j : Fin n) :
    aztecVertexEquiv n (.black i j) = Sum.inl (i, j) := by rfl

/-- Evaluation of `aztecVertexEquiv` on white vertices. -/
@[simp] theorem aztecVertexEquiv_white (n : ℕ) (i : Fin n) (j : Fin (n + 1)) :
    aztecVertexEquiv n (.white i j) = Sum.inr (i, j) := by rfl

/-- Evaluation of `(aztecVertexEquiv n).symm` on the left summand. -/
@[simp] theorem aztecVertexEquiv_symm_inl (n : ℕ) (p : Fin (n + 1) × Fin n) :
    (aztecVertexEquiv n).symm (Sum.inl p) = .black p.1 p.2 := by rfl

/-- Evaluation of `(aztecVertexEquiv n).symm` on the right summand. -/
@[simp] theorem aztecVertexEquiv_symm_inr (n : ℕ) (p : Fin n × Fin (n + 1)) :
    (aztecVertexEquiv n).symm (Sum.inr p) = .white p.1 p.2 := by rfl

instance instFintypeAztecVertex (n : ℕ) : Fintype (AztecVertex n) :=
  Fintype.ofEquiv _ (aztecVertexEquiv n).symm

/-- The Aztec diamond of size `n` has `2 * n * (n + 1)` vertices. -/
theorem card_aztecVertex (n : ℕ) : Fintype.card (AztecVertex n) = 2 * n * (n + 1) := by
  rw [Fintype.card_congr (aztecVertexEquiv n), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

/-- The rotated Aztec diamond simple graph of size `n`. A black vertex `(i, j)` is adjacent to a
white vertex `(i', j')` iff `i ∈ {i', i' + 1}` and `j' ∈ {j, j + 1}`. -/
def aztecGraph (n : ℕ) : SimpleGraph (AztecVertex n) where
  Adj u v :=
    match u, v with
    | .black i j, .white i' j' | .white i' j', .black i j =>
      (i.val = i'.val ∨ i.val = i'.val + 1) ∧ (j'.val = j.val ∨ j'.val = j.val + 1)
    | .black _ _, .black _ _ | .white _ _, .white _ _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u ↦ by cases u <;> exact id⟩

instance instDecidableRelAztecGraphAdj (n : ℕ) : DecidableRel (aztecGraph n).Adj
  | .black i j, .white i' j' =>
    inferInstanceAs (Decidable
      ((i.val = i'.val ∨ i.val = i'.val + 1) ∧ (j'.val = j.val ∨ j'.val = j.val + 1)))
  | .white i' j', .black i j =>
    inferInstanceAs (Decidable
      ((i.val = i'.val ∨ i.val = i'.val + 1) ∧ (j'.val = j.val ∨ j'.val = j.val + 1)))
  | .black _ _, .black _ _ => inferInstanceAs (Decidable False)
  | .white _ _, .white _ _ => inferInstanceAs (Decidable False)

/-- Adjacency characterization between a black vertex and a white vertex in `aztecGraph n`. -/
@[simp] theorem aztecGraph_adj_black_white {n : ℕ} (i : Fin (n + 1)) (j : Fin n)
    (i' : Fin n) (j' : Fin (n + 1)) :
    (aztecGraph n).Adj (.black i j) (.white i' j') ↔
      (i.val = i'.val ∨ i.val = i'.val + 1) ∧ (j'.val = j.val ∨ j'.val = j.val + 1) := Iff.rfl

/-- Adjacency characterization between a white vertex and a black vertex in `aztecGraph n`. -/
@[simp] theorem aztecGraph_adj_white_black {n : ℕ} (i' : Fin n) (j' : Fin (n + 1))
    (i : Fin (n + 1)) (j : Fin n) :
    (aztecGraph n).Adj (.white i' j') (.black i j) ↔
      (i.val = i'.val ∨ i.val = i'.val + 1) ∧ (j'.val = j.val ∨ j'.val = j.val + 1) := Iff.rfl

/-- No two black vertices are adjacent in `aztecGraph n`. -/
@[simp] theorem aztecGraph_adj_black_black {n : ℕ} (i₁ i₂ : Fin (n + 1)) (j₁ j₂ : Fin n) :
    ¬ (aztecGraph n).Adj (.black i₁ j₁) (.black i₂ j₂) := by exact id

/-- No two white vertices are adjacent in `aztecGraph n`. -/
@[simp] theorem aztecGraph_adj_white_white {n : ℕ} (i₁ i₂ : Fin n) (j₁ j₂ : Fin (n + 1)) :
    ¬ (aztecGraph n).Adj (.white i₁ j₁) (.white i₂ j₂) := by exact id

/-- Northwest edge of face `(i, j)` in `aztecGraph n`, joining `black i j` to `white i j`. -/
def aztecNWEdge {n : ℕ} (i j : Fin n) : Sym2 (AztecVertex n) :=
  s(.black i.castSucc j, .white i j.castSucc)

/-- Southwest edge of face `(i, j)` in `aztecGraph n`, joining `black i j` to `white i (j + 1)`. -/
def aztecSWEdge {n : ℕ} (i j : Fin n) : Sym2 (AztecVertex n) :=
  s(.black i.castSucc j, .white i j.succ)

/-- Northeast edge of face `(i, j)` in `aztecGraph n`, joining `white i j` to `black (i + 1) j`. -/
def aztecNEEdge {n : ℕ} (i j : Fin n) : Sym2 (AztecVertex n) :=
  s(.white i j.castSucc, .black i.succ j)

/-- Southeast edge of face `(i, j)` in `aztecGraph n`, joining `white i (j + 1)` to
`black (i + 1) j`. -/
def aztecSEEdge {n : ℕ} (i j : Fin n) : Sym2 (AztecVertex n) :=
  s(.white i j.succ, .black i.succ j)

/-- Unfolding formula for `SimpleGraph.aztecNWEdge`. -/
theorem aztecNWEdge_def {n : ℕ} (i j : Fin n) :
    aztecNWEdge i j = s(.black i.castSucc j, .white i j.castSucc) := by rfl

/-- Unfolding formula for `SimpleGraph.aztecSWEdge`. -/
theorem aztecSWEdge_def {n : ℕ} (i j : Fin n) :
    aztecSWEdge i j = s(.black i.castSucc j, .white i j.succ) := by rfl

/-- Unfolding formula for `SimpleGraph.aztecNEEdge`. -/
theorem aztecNEEdge_def {n : ℕ} (i j : Fin n) :
    aztecNEEdge i j = s(.white i j.castSucc, .black i.succ j) := by rfl

/-- Unfolding formula for `SimpleGraph.aztecSEEdge`. -/
theorem aztecSEEdge_def {n : ℕ} (i j : Fin n) :
    aztecSEEdge i j = s(.white i j.succ, .black i.succ j) := by rfl

/-- Every northwest edge lies in the edge set of `aztecGraph n`. -/
@[simp] theorem aztecNWEdge_mem_edgeSet {n : ℕ} (i j : Fin n) :
    aztecNWEdge i j ∈ (aztecGraph n).edgeSet := by
  rw [aztecNWEdge_def, (aztecGraph n).mem_edgeSet, aztecGraph_adj_black_white]
  exact ⟨Or.inl rfl, Or.inl rfl⟩

/-- Every southwest edge lies in the edge set of `aztecGraph n`. -/
@[simp] theorem aztecSWEdge_mem_edgeSet {n : ℕ} (i j : Fin n) :
    aztecSWEdge i j ∈ (aztecGraph n).edgeSet := by
  rw [aztecSWEdge_def, (aztecGraph n).mem_edgeSet, aztecGraph_adj_black_white]
  exact ⟨Or.inl rfl, Or.inr rfl⟩

/-- Every northeast edge lies in the edge set of `aztecGraph n`. -/
@[simp] theorem aztecNEEdge_mem_edgeSet {n : ℕ} (i j : Fin n) :
    aztecNEEdge i j ∈ (aztecGraph n).edgeSet := by
  rw [aztecNEEdge_def, (aztecGraph n).mem_edgeSet, aztecGraph_adj_white_black]
  exact ⟨Or.inr rfl, Or.inl rfl⟩

/-- Every southeast edge lies in the edge set of `aztecGraph n`. -/
@[simp] theorem aztecSEEdge_mem_edgeSet {n : ℕ} (i j : Fin n) :
    aztecSEEdge i j ∈ (aztecGraph n).edgeSet := by
  rw [aztecSEEdge_def, (aztecGraph n).mem_edgeSet, aztecGraph_adj_white_black]
  exact ⟨Or.inr rfl, Or.inr rfl⟩

private lemma sym2_black_white_eq_iff {n : ℕ} (i₁ i₂ : Fin (n + 1)) (j₁ j₂ : Fin n)
    (u₁ u₂ : Fin n) (v₁ v₂ : Fin (n + 1)) :
    s(AztecVertex.black i₁ j₁, AztecVertex.white u₁ v₁) =
      s(AztecVertex.black i₂ j₂, AztecVertex.white u₂ v₂) ↔
      i₁ = i₂ ∧ j₁ = j₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  rw [Sym2.eq_iff]
  refine ⟨?_, fun ⟨rfl, rfl, rfl, rfl⟩ ↦ Or.inl ⟨rfl, rfl⟩⟩
  rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
  · injection h1 with hi hj; injection h2 with hu hv; exact ⟨hi, hj, hu, hv⟩
  · exact absurd h1 (by simp)

/-- The northwest edge map `(i, j) ↦ aztecNWEdge i j` is injective. -/
theorem aztecNWEdge_injective {n : ℕ} :
    Function.Injective (fun p : Fin n × Fin n ↦ aztecNWEdge p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h; dsimp only at h
  rw [aztecNWEdge_def, aztecNWEdge_def, sym2_black_white_eq_iff] at h
  exact Prod.ext h.2.2.1 h.2.1

/-- The southwest edge map `(i, j) ↦ aztecSWEdge i j` is injective. -/
theorem aztecSWEdge_injective {n : ℕ} :
    Function.Injective (fun p : Fin n × Fin n ↦ aztecSWEdge p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h; dsimp only at h
  rw [aztecSWEdge_def, aztecSWEdge_def, sym2_black_white_eq_iff] at h
  exact Prod.ext h.2.2.1 h.2.1

/-- The northeast edge map `(i, j) ↦ aztecNEEdge i j` is injective. -/
theorem aztecNEEdge_injective {n : ℕ} :
    Function.Injective (fun p : Fin n × Fin n ↦ aztecNEEdge p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h; dsimp only at h
  rw [aztecNEEdge_def, aztecNEEdge_def, Sym2.eq_swap, Sym2.eq_swap (a := AztecVertex.white i₂ _),
    sym2_black_white_eq_iff] at h
  exact Prod.ext h.2.2.1 h.2.1

/-- The southeast edge map `(i, j) ↦ aztecSEEdge i j` is injective. -/
theorem aztecSEEdge_injective {n : ℕ} :
    Function.Injective (fun p : Fin n × Fin n ↦ aztecSEEdge p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h; dsimp only at h
  rw [aztecSEEdge_def, aztecSEEdge_def, Sym2.eq_swap, Sym2.eq_swap (a := AztecVertex.white i₂ _),
    sym2_black_white_eq_iff] at h
  exact Prod.ext h.2.2.1 h.2.1

/-- Northwest and southwest edges are always distinct. -/
@[simp] theorem aztecNWEdge_ne_aztecSWEdge {n : ℕ} (i₁ j₁ i₂ j₂ : Fin n) :
    aztecNWEdge i₁ j₁ ≠ aztecSWEdge i₂ j₂ := by
  rw [aztecNWEdge_def, aztecSWEdge_def, ne_eq, sym2_black_white_eq_iff]
  rintro ⟨_, hj, _, hv⟩
  have h := congrArg Fin.val hv; simp only [Fin.val_castSucc, Fin.val_succ, hj] at h; omega

/-- Northwest and northeast edges are always distinct. -/
@[simp] theorem aztecNWEdge_ne_aztecNEEdge {n : ℕ} (i₁ j₁ i₂ j₂ : Fin n) :
    aztecNWEdge i₁ j₁ ≠ aztecNEEdge i₂ j₂ := by
  rw [aztecNWEdge_def, aztecNEEdge_def, Sym2.eq_swap (a := AztecVertex.white i₂ _), ne_eq,
    sym2_black_white_eq_iff]
  rintro ⟨hi, _, hu, _⟩
  have h := congrArg Fin.val hi; simp only [Fin.val_castSucc, Fin.val_succ, hu] at h; omega

/-- Northwest and southeast edges are always distinct. -/
@[simp] theorem aztecNWEdge_ne_aztecSEEdge {n : ℕ} (i₁ j₁ i₂ j₂ : Fin n) :
    aztecNWEdge i₁ j₁ ≠ aztecSEEdge i₂ j₂ := by
  rw [aztecNWEdge_def, aztecSEEdge_def, Sym2.eq_swap (a := AztecVertex.white i₂ _), ne_eq,
    sym2_black_white_eq_iff]
  rintro ⟨hi, _, hu, _⟩
  have h := congrArg Fin.val hi; simp only [Fin.val_castSucc, Fin.val_succ, hu] at h; omega

/-- Southwest and northeast edges are always distinct. -/
@[simp] theorem aztecSWEdge_ne_aztecNEEdge {n : ℕ} (i₁ j₁ i₂ j₂ : Fin n) :
    aztecSWEdge i₁ j₁ ≠ aztecNEEdge i₂ j₂ := by
  rw [aztecSWEdge_def, aztecNEEdge_def, Sym2.eq_swap (a := AztecVertex.white i₂ _), ne_eq,
    sym2_black_white_eq_iff]
  rintro ⟨hi, _, hu, _⟩
  have h := congrArg Fin.val hi; simp only [Fin.val_castSucc, Fin.val_succ, hu] at h; omega

/-- Southwest and southeast edges are always distinct. -/
@[simp] theorem aztecSWEdge_ne_aztecSEEdge {n : ℕ} (i₁ j₁ i₂ j₂ : Fin n) :
    aztecSWEdge i₁ j₁ ≠ aztecSEEdge i₂ j₂ := by
  rw [aztecSWEdge_def, aztecSEEdge_def, Sym2.eq_swap (a := AztecVertex.white i₂ _), ne_eq,
    sym2_black_white_eq_iff]
  rintro ⟨hi, _, hu, _⟩
  have h := congrArg Fin.val hi; simp only [Fin.val_castSucc, Fin.val_succ, hu] at h; omega

/-- Northeast and southeast edges are always distinct. -/
@[simp] theorem aztecNEEdge_ne_aztecSEEdge {n : ℕ} (i₁ j₁ i₂ j₂ : Fin n) :
    aztecNEEdge i₁ j₁ ≠ aztecSEEdge i₂ j₂ := by
  rw [aztecNEEdge_def, aztecSEEdge_def, Sym2.eq_swap, Sym2.eq_swap (a := AztecVertex.white i₂ _),
    ne_eq, sym2_black_white_eq_iff]
  rintro ⟨_, hj, _, hv⟩
  have h := congrArg Fin.val hv; simp only [Fin.val_castSucc, Fin.val_succ, hj] at h; omega

private lemma mem_edgeSet_black_white_classify {n : ℕ} {i : Fin (n + 1)} {j : Fin n}
    {i' : Fin n} {j' : Fin (n + 1)} (h : (aztecGraph n).Adj (.black i j) (.white i' j')) :
    (∃ u v : Fin n, s(.black i j, .white i' j') = aztecNWEdge u v) ∨
    (∃ u v : Fin n, s(.black i j, .white i' j') = aztecSWEdge u v) ∨
    (∃ u v : Fin n, s(.black i j, .white i' j') = aztecNEEdge u v) ∨
    (∃ u v : Fin n, s(.black i j, .white i' j') = aztecSEEdge u v) := by
  rw [aztecGraph_adj_black_white] at h
  rcases h with ⟨hi | hi, hj | hj⟩
  · have hi' : i = i'.castSucc := Fin.ext hi
    have hj' : j' = j.castSucc := Fin.ext hj
    left; exact ⟨i', j, by rw [aztecNWEdge_def, hi', hj']⟩
  · have hi' : i = i'.castSucc := Fin.ext hi
    have hj' : j' = j.succ := Fin.ext hj
    right; left; exact ⟨i', j, by rw [aztecSWEdge_def, hi', hj']⟩
  · have hi' : i = i'.succ := Fin.ext hi
    have hj' : j' = j.castSucc := Fin.ext hj
    right; right; left; exact ⟨i', j, by rw [aztecNEEdge_def, Sym2.eq_swap, hi', hj']⟩
  · have hi' : i = i'.succ := Fin.ext hi
    have hj' : j' = j.succ := Fin.ext hj
    right; right; right; exact ⟨i', j, by rw [aztecSEEdge_def, Sym2.eq_swap, hi', hj']⟩

/-- Every edge of `aztecGraph n` belongs to one of the four edge families (NW, SW, NE, SE). -/
theorem mem_aztecGraph_edgeSet_iff {n : ℕ} (e : Sym2 (AztecVertex n)) :
    e ∈ (aztecGraph n).edgeSet ↔
      (∃ i j : Fin n, e = aztecNWEdge i j) ∨ (∃ i j : Fin n, e = aztecSWEdge i j) ∨
      (∃ i j : Fin n, e = aztecNEEdge i j) ∨ (∃ i j : Fin n, e = aztecSEEdge i j) := by
  constructor
  · intro he
    induction e using Sym2.ind with
    | _ u v =>
      rw [(aztecGraph n).mem_edgeSet] at he
      cases u with
      | black i j =>
        cases v with
        | black _ _ => exact absurd he (aztecGraph_adj_black_black _ _ _ _)
        | white i' j' => exact mem_edgeSet_black_white_classify he
      | white i' j' =>
        cases v with
        | white _ _ => exact absurd he (aztecGraph_adj_white_white _ _ _ _)
        | black i j =>
          rw [Sym2.eq_swap]
          exact mem_edgeSet_black_white_classify (((aztecGraph n).adj_comm _ _).mp he)
  · rintro (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩) <;> simp

private def aztecCanonicalPartner (n : ℕ) : AztecVertex n → AztecVertex n
  | .black i j =>
    if h : j.val < i.val then .white ⟨i.val - 1, by omega⟩ j.castSucc
    else .white ⟨i.val, by omega⟩ j.succ
  | .white u v =>
    if h : v.val ≤ u.val then .black u.succ ⟨v.val, by omega⟩
    else .black u.castSucc ⟨v.val - 1, by omega⟩

private lemma aztecCanonicalPartner_invol (n : ℕ) (x : AztecVertex n) :
    aztecCanonicalPartner n (aztecCanonicalPartner n x) = x := by
  cases x with
  | black i j =>
    by_cases h1 : j.val < i.val
    · have h2 : j.castSucc.val ≤ (⟨i.val - 1, by omega⟩ : Fin n).val := by simp; omega
      simp only [aztecCanonicalPartner, h1, h2, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega
    · have h2 : ¬ j.succ.val ≤ (⟨i.val, by omega⟩ : Fin n).val := by simp; omega
      simp only [aztecCanonicalPartner, h1, h2, ↓reduceDIte]
      congr 1
  | white u v =>
    by_cases h1 : v.val ≤ u.val
    · have h2 : (⟨v.val, by omega⟩ : Fin n).val < u.succ.val := by simp; omega
      simp only [aztecCanonicalPartner, h1, h2, ↓reduceDIte]
      congr 1
    · have h2 : ¬ (⟨v.val - 1, by omega⟩ : Fin n).val < u.castSucc.val := by simp; omega
      simp only [aztecCanonicalPartner, h1, h2, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega

private lemma aztecCanonicalPartner_adj (n : ℕ) (x : AztecVertex n) :
    (aztecGraph n).Adj x (aztecCanonicalPartner n x) := by
  cases x with
  | black i j =>
    dsimp [aztecCanonicalPartner]; split_ifs
    · rw [aztecGraph_adj_black_white]; exact ⟨Or.inr (by dsimp; omega), Or.inl rfl⟩
    · rw [aztecGraph_adj_black_white]; exact ⟨Or.inl rfl, Or.inr rfl⟩
  | white u v =>
    dsimp [aztecCanonicalPartner]; split_ifs
    · rw [aztecGraph_adj_white_black]; exact ⟨Or.inr rfl, Or.inl rfl⟩
    · rw [aztecGraph_adj_white_black]; exact ⟨Or.inl rfl, Or.inr (by dsimp; omega)⟩

private lemma aztecCanonicalPartner_black_isWhite (n : ℕ) (i : Fin (n + 1)) (j : Fin n) :
    ∃ u v, aztecCanonicalPartner n (.black i j) = .white u v := by
  dsimp [aztecCanonicalPartner]; split_ifs <;> exact ⟨_, _, rfl⟩

/-- Canonical perfect matching of `aztecGraph n`, matching `black i j` via a northeast edge when
`j < i` and via a southwest edge when `i ≤ j`. -/
def aztecCanonicalMatching (n : ℕ) : (aztecGraph n).PerfectMatching where
  edges := Finset.univ.image fun p : Fin (n + 1) × Fin n ↦
    s(AztecVertex.black p.1 p.2, aztecCanonicalPartner n (.black p.1 p.2))
  isPerfectMatching := by
    rw [SimpleGraph.isPerfectMatchingSet_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at he
      obtain ⟨⟨i, j⟩, rfl⟩ := he
      exact (aztecGraph n).mem_edgeSet.mpr (aztecCanonicalPartner_adj n (.black i j))
    · intro e₁ he₁ e₂ he₂ hne
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at he₁ he₂
      obtain ⟨⟨i₁, j₁⟩, rfl⟩ := he₁; obtain ⟨⟨i₂, j₂⟩, rfl⟩ := he₂
      rw [Set.disjoint_left]; intro x hx₁ hx₂
      obtain ⟨u₁, v₁, h₁⟩ := aztecCanonicalPartner_black_isWhite n i₁ j₁
      obtain ⟨u₂, v₂, h₂⟩ := aztecCanonicalPartner_black_isWhite n i₂ j₂
      rcases Sym2.mem_iff.mp hx₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hx₂ with h | h
      · rw [h] at hne; exact hne rfl
      · rw [h₂] at h; exact absurd h (by simp)
      · rw [h₁] at h; exact absurd h (by simp)
      · have hbk : AztecVertex.black i₁ j₁ = AztecVertex.black i₂ j₂ := by
          have := congrArg (aztecCanonicalPartner n) h
          rwa [aztecCanonicalPartner_invol, aztecCanonicalPartner_invol] at this
        rw [hbk] at hne; exact hne rfl
    · intro x
      cases x with
      | black i j =>
        refine ⟨s(.black i j, aztecCanonicalPartner n (.black i j)), ?_, Sym2.mem_mk_left _ _⟩
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
        exact ⟨(i, j), rfl⟩
      | white u v =>
        have hinv := aztecCanonicalPartner_invol n (.white u v)
        cases hbk : aztecCanonicalPartner n (.white u v) with
        | white _ _ =>
          have hadj := aztecCanonicalPartner_adj n (.white u v)
          rw [hbk] at hadj; exact absurd hadj (aztecGraph_adj_white_white _ _ _ _)
        | black i j =>
          rw [hbk] at hinv
          refine ⟨s(.black i j, aztecCanonicalPartner n (.black i j)), ?_, ?_⟩
          · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
            exact ⟨(i, j), rfl⟩
          · rw [hinv]; exact Sym2.mem_mk_right _ _

/-- Definitional edge-set unfolding of `aztecCanonicalMatching`. -/
theorem aztecCanonicalMatching_def (n : ℕ) :
    (aztecCanonicalMatching n).edges = Finset.univ.image fun p : Fin (n + 1) × Fin n ↦
      s(.black p.1 p.2, if h : p.2.val < p.1.val then
        .white ⟨p.1.val - 1, by have := p.1.isLt; omega⟩ p.2.castSucc
      else .white ⟨p.1.val, by have := p.2.isLt; omega⟩ p.2.succ) := by rfl

/-- Every Aztec diamond graph `aztecGraph n` admits at least one perfect matching. -/
instance instNonemptyAztecPerfectMatching (n : ℕ) : Nonempty (aztecGraph n).PerfectMatching :=
  ⟨aztecCanonicalMatching n⟩

end AztecGraph

end SimpleGraph

namespace ProbabilityTheory

open SimpleGraph

section StandardWeights

private def aztecStdWeightPair {n : ℕ} (a b : Fin n → Fin n → ℝ) :
    AztecVertex n → AztecVertex n → ℝ
  | .black i j, .white i' j' | .white i' j', .black i j =>
    if i.val = i'.val ∧ j'.val = j.val then a i' j
    else if i.val = i'.val ∧ j'.val = j.val + 1 then b i' j
    else 1
  | .black _ _, .black _ _ | .white _ _, .white _ _ => 1

private lemma aztecStdWeightPair_symm {n : ℕ} (a b : Fin n → Fin n → ℝ)
    (u v : AztecVertex n) : aztecStdWeightPair a b u v = aztecStdWeightPair a b v u := by
  cases u <;> cases v <;> rfl

/-- Standard Aztec diamond edge weight function assigning `a i j` to northwest edges, `b i j` to
southwest edges, and `1` to northeast and southeast edges (and all non-edges). -/
def aztecStdWeight {n : ℕ} (a b : Fin n → Fin n → ℝ) : Sym2 (AztecVertex n) → ℝ :=
  Sym2.lift ⟨aztecStdWeightPair a b, aztecStdWeightPair_symm a b⟩

/-- Unfolding formula for `ProbabilityTheory.aztecStdWeight` on a black-white pair. -/
theorem aztecStdWeight_black_white {n : ℕ} (a b : Fin n → Fin n → ℝ)
    (i : Fin (n + 1)) (j : Fin n) (i' : Fin n) (j' : Fin (n + 1)) :
    aztecStdWeight a b s(.black i j, .white i' j') =
      if i.val = i'.val ∧ j'.val = j.val then a i' j
      else if i.val = i'.val ∧ j'.val = j.val + 1 then b i' j
      else 1 := by rfl

/-- Evaluation of `aztecStdWeight` on a northwest edge. -/
@[simp] theorem aztecStdWeight_aztecNWEdge {n : ℕ} (a b : Fin n → Fin n → ℝ) (i j : Fin n) :
    aztecStdWeight a b (aztecNWEdge i j) = a i j := by
  rw [aztecNWEdge_def, aztecStdWeight_black_white]; simp

/-- Evaluation of `aztecStdWeight` on a southwest edge. -/
@[simp] theorem aztecStdWeight_aztecSWEdge {n : ℕ} (a b : Fin n → Fin n → ℝ) (i j : Fin n) :
    aztecStdWeight a b (aztecSWEdge i j) = b i j := by
  rw [aztecSWEdge_def, aztecStdWeight_black_white]; simp

/-- Evaluation of `aztecStdWeight` on a northeast edge. -/
@[simp] theorem aztecStdWeight_aztecNEEdge {n : ℕ} (a b : Fin n → Fin n → ℝ) (i j : Fin n) :
    aztecStdWeight a b (aztecNEEdge i j) = 1 := by
  rw [aztecNEEdge_def, Sym2.eq_swap, aztecStdWeight_black_white]; simp

/-- Evaluation of `aztecStdWeight` on a southeast edge. -/
@[simp] theorem aztecStdWeight_aztecSEEdge {n : ℕ} (a b : Fin n → Fin n → ℝ) (i j : Fin n) :
    aztecStdWeight a b (aztecSEEdge i j) = 1 := by
  rw [aztecSEEdge_def, Sym2.eq_swap, aztecStdWeight_black_white]; simp

/-- Nonnegativity of `aztecStdWeight` whenever all face weights `a, b` are nonnegative. -/
theorem aztecStdWeight_nonneg {n : ℕ} {a b : Fin n → Fin n → ℝ}
    (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i j, 0 ≤ b i j) (e : Sym2 (AztecVertex n)) :
    0 ≤ aztecStdWeight a b e := by
  induction e using Sym2.ind with
  | _ u v =>
    cases u <;> cases v
    · exact zero_le_one
    · rw [aztecStdWeight_black_white]
      split_ifs <;> first | exact ha _ _ | exact hb _ _ | exact zero_le_one
    · rw [Sym2.eq_swap, aztecStdWeight_black_white]
      split_ifs <;> first | exact ha _ _ | exact hb _ _ | exact zero_le_one
    · exact zero_le_one

/-- Strict positivity of `aztecStdWeight` whenever all face weights `a, b` are strictly positive. -/
theorem aztecStdWeight_pos {n : ℕ} {a b : Fin n → Fin n → ℝ}
    (ha : ∀ i j, 0 < a i j) (hb : ∀ i j, 0 < b i j) (e : Sym2 (AztecVertex n)) :
    0 < aztecStdWeight a b e := by
  induction e using Sym2.ind with
  | _ u v =>
    cases u <;> cases v
    · exact zero_lt_one
    · rw [aztecStdWeight_black_white]
      split_ifs <;> first | exact ha _ _ | exact hb _ _ | exact zero_lt_one
    · rw [Sym2.eq_swap, aztecStdWeight_black_white]
      split_ifs <;> first | exact ha _ _ | exact hb _ _ | exact zero_lt_one
    · exact zero_lt_one

/-- The dimer partition function of the size-`n` Aztec diamond with standard weights `(a, b)`. -/
noncomputable def aztecPartitionFn (n : ℕ) (a b : Fin n → Fin n → ℝ) : ℝ :=
  dimerPartitionFn (aztecGraph n) (aztecStdWeight a b)

/-- Unfolding formula for `ProbabilityTheory.aztecPartitionFn`. -/
theorem aztecPartitionFn_def (n : ℕ) (a b : Fin n → Fin n → ℝ) :
    aztecPartitionFn n a b = dimerPartitionFn (aztecGraph n) (aztecStdWeight a b) := by rfl

/-- Nonnegativity of `aztecPartitionFn` under nonnegative face weights. -/
theorem aztecPartitionFn_nonneg {n : ℕ} {a b : Fin n → Fin n → ℝ}
    (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i j, 0 ≤ b i j) :
    0 ≤ aztecPartitionFn n a b :=
  dimerPartitionFn_nonneg fun e _ ↦ aztecStdWeight_nonneg ha hb e

/-- Strict positivity of `aztecPartitionFn` under strictly positive face weights. -/
theorem aztecPartitionFn_pos {n : ℕ} {a b : Fin n → Fin n → ℝ}
    (ha : ∀ i j, 0 < a i j) (hb : ∀ i j, 0 < b i j) :
    0 < aztecPartitionFn n a b :=
  dimerPartitionFn_pos_of_pos fun e _ ↦ aztecStdWeight_pos ha hb e

/-- The size-`0` Aztec diamond has partition function `1`. -/
theorem aztecPartitionFn_zero (a b : Fin 0 → Fin 0 → ℝ) :
    aztecPartitionFn 0 a b = 1 := by
  have noVert : ∀ u : AztecVertex 0, False
    | .black _ j => Fin.elim0 j
    | .white i _ => Fin.elim0 i
  have huniv : (Finset.univ : Finset (aztecGraph 0).PerfectMatching) =
      {aztecCanonicalMatching 0} := by
    ext M; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply SimpleGraph.PerfectMatching.ext; ext e
    induction e using Sym2.ind with | _ u _ => exact (noVert u).elim
  have hempty : (aztecCanonicalMatching 0).edges = ∅ := by
    ext e; induction e using Sym2.ind with | _ u _ => exact (noVert u).elim
  rw [aztecPartitionFn_def, dimerPartitionFn_def, huniv, Finset.sum_singleton, hempty,
    dimerWeight_empty]

private def cycleFourToAztecOne : SimpleGraph.cycleGraph 4 ≃g aztecGraph 1 where
  toFun
    | 0 => .black 0 0
    | 1 => .white 0 0
    | 2 => .black 1 0
    | 3 => .white 0 1
  invFun
    | .black ⟨0, _⟩ ⟨0, _⟩ => 0
    | .white ⟨0, _⟩ ⟨0, _⟩ => 1
    | .black ⟨1, _⟩ ⟨0, _⟩ => 2
    | .white ⟨0, _⟩ ⟨1, _⟩ => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by
    cases x with
    | black i j => fin_cases i <;> fin_cases j <;> simp
    | white i j => fin_cases i; fin_cases j <;> simp
  map_rel_iff' {x y} := by
    fin_cases x <;> fin_cases y <;> simp only [SimpleGraph.cycleGraph_adj] <;> decide

/-- The size-`1` Aztec diamond has partition function `a 0 0 + b 0 0`. -/
theorem aztecPartitionFn_one (a b : Fin 1 → Fin 1 → ℝ) :
    aztecPartitionFn 1 a b = a 0 0 + b 0 0 := by
  rw [aztecPartitionFn_def, dimerPartitionFn_iso cycleFourToAztecOne,
    dimerPartitionFn_cycleGraph_four]
  have h01 : Sym2.map cycleFourToAztecOne s(0, 1) = aztecNWEdge 0 0 := rfl
  have h23 : Sym2.map cycleFourToAztecOne s(2, 3) = aztecSEEdge 0 0 := by
    rw [aztecSEEdge_def, Sym2.eq_swap]; rfl
  have h12 : Sym2.map cycleFourToAztecOne s(1, 2) = aztecNEEdge 0 0 := rfl
  have h30 : Sym2.map cycleFourToAztecOne s(3, 0) = aztecSWEdge 0 0 := by
    rw [aztecSWEdge_def, Sym2.eq_swap]; rfl
  rw [h01, h23, h12, h30, aztecStdWeight_aztecNWEdge, aztecStdWeight_aztecSEEdge,
    aztecStdWeight_aztecNEEdge, aztecStdWeight_aztecSWEdge, mul_one, one_mul]

/-- The Boltzmann dimer probability of a perfect matching of the size-`n` Aztec diamond. -/
noncomputable def aztecDimerProb (n : ℕ) (a b : Fin n → Fin n → ℝ)
    (M : (aztecGraph n).PerfectMatching) : ℝ :=
  dimerProb (aztecGraph n) (aztecStdWeight a b) M

/-- Unfolding formula for `ProbabilityTheory.aztecDimerProb`. -/
theorem aztecDimerProb_def (n : ℕ) (a b : Fin n → Fin n → ℝ)
    (M : (aztecGraph n).PerfectMatching) :
    aztecDimerProb n a b M = dimerProb (aztecGraph n) (aztecStdWeight a b) M := by rfl

/-- Nonnegativity of `aztecDimerProb` under nonnegative face weights. -/
theorem aztecDimerProb_nonneg {n : ℕ} {a b : Fin n → Fin n → ℝ}
    (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i j, 0 ≤ b i j) (M : (aztecGraph n).PerfectMatching) :
    0 ≤ aztecDimerProb n a b M :=
  dimerProb_nonneg (fun e _ ↦ aztecStdWeight_nonneg ha hb e) M

/-- The Aztec diamond dimer probabilities sum to `1` whenever the partition function is nonzero. -/
theorem sum_aztecDimerProb {n : ℕ} {a b : Fin n → Fin n → ℝ}
    (hZ : aztecPartitionFn n a b ≠ 0) :
    ∑ M : (aztecGraph n).PerfectMatching, aztecDimerProb n a b M = 1 :=
  sum_dimerProb_eq_one hZ

/-- The Boltzmann dimer probability measure on perfect matchings of the size-`n` Aztec diamond. -/
noncomputable def aztecDimerMeasure (n : ℕ) (a b : Fin n → Fin n → ℝ) :
    Measure (aztecGraph n).PerfectMatching :=
  dimerMeasure (aztecGraph n) (aztecStdWeight a b)

/-- Unfolding formula for `ProbabilityTheory.aztecDimerMeasure`. -/
theorem aztecDimerMeasure_def (n : ℕ) (a b : Fin n → Fin n → ℝ) :
    aztecDimerMeasure n a b = dimerMeasure (aztecGraph n) (aztecStdWeight a b) := by rfl

/-- Singleton mass of `ProbabilityTheory.aztecDimerMeasure`. -/
@[simp] theorem aztecDimerMeasure_singleton (n : ℕ) (a b : Fin n → Fin n → ℝ)
    (M : (aztecGraph n).PerfectMatching) :
    aztecDimerMeasure n a b {M} = ENNReal.ofReal (aztecDimerProb n a b M) :=
  dimerMeasure_singleton (aztecGraph n) (aztecStdWeight a b) M

/-- `aztecDimerMeasure` is a probability measure whenever all face weights are positive. -/
theorem isProbabilityMeasure_aztecDimerMeasure {n : ℕ} {a b : Fin n → Fin n → ℝ}
    (ha : ∀ i j, 0 < a i j) (hb : ∀ i j, 0 < b i j) :
    IsProbabilityMeasure (aztecDimerMeasure n a b) :=
  isProbabilityMeasure_dimerMeasure
    (fun e _ ↦ aztecStdWeight_nonneg (fun i j ↦ (ha i j).le) (fun i j ↦ (hb i j).le) e)
    (aztecPartitionFn_pos ha hb)

end StandardWeights

section TurningPointsAndSlices

/-- North turning point of a matching `M`: the number of northwest edges incident to a white
vertex in the top row. -/
def aztecTurningNorth {n : ℕ} (M : (aztecGraph n).PerfectMatching) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦
    aztecNWEdge i ⟨0, Nat.zero_lt_of_lt i.isLt⟩ ∈ M.edges).card

/-- East turning point of a matching `M`: the number of northeast edges incident to a black
vertex in the rightmost column. -/
def aztecTurningEast {n : ℕ} (M : (aztecGraph n).PerfectMatching) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦
    aztecNEEdge ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt j.isLt) Nat.one_pos⟩ j ∈ M.edges).card

/-- South turning point of a matching `M`: the number of southwest edges incident to a white
vertex in the bottom row. -/
def aztecTurningSouth {n : ℕ} (M : (aztecGraph n).PerfectMatching) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦
    aztecSWEdge i ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ ∈ M.edges).card

/-- West turning point of a matching `M`: the number of northwest edges incident to a black
vertex in the leftmost column. -/
def aztecTurningWest {n : ℕ} (M : (aztecGraph n).PerfectMatching) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦
    aztecNWEdge ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j ∈ M.edges).card

/-- Unfolding formula for `ProbabilityTheory.aztecTurningNorth`. -/
theorem aztecTurningNorth_def {n : ℕ} (M : (aztecGraph n).PerfectMatching) :
    aztecTurningNorth M =
      (Finset.univ.filter fun i : Fin n ↦
        aztecNWEdge i ⟨0, Nat.zero_lt_of_lt i.isLt⟩ ∈ M.edges).card := by rfl

/-- Unfolding formula for `ProbabilityTheory.aztecTurningEast`. -/
theorem aztecTurningEast_def {n : ℕ} (M : (aztecGraph n).PerfectMatching) :
    aztecTurningEast M =
      (Finset.univ.filter fun j : Fin n ↦
        aztecNEEdge ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt j.isLt) Nat.one_pos⟩ j ∈
          M.edges).card := by rfl

/-- Unfolding formula for `ProbabilityTheory.aztecTurningSouth`. -/
theorem aztecTurningSouth_def {n : ℕ} (M : (aztecGraph n).PerfectMatching) :
    aztecTurningSouth M =
      (Finset.univ.filter fun i : Fin n ↦
        aztecSWEdge i ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ ∈
          M.edges).card := by rfl

/-- Unfolding formula for `ProbabilityTheory.aztecTurningWest`. -/
theorem aztecTurningWest_def {n : ℕ} (M : (aztecGraph n).PerfectMatching) :
    aztecTurningWest M =
      (Finset.univ.filter fun j : Fin n ↦
        aztecNWEdge ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j ∈ M.edges).card := by rfl

/-- Upper bound `aztecTurningNorth M ≤ n`. -/
theorem aztecTurningNorth_le {n : ℕ} (M : (aztecGraph n).PerfectMatching) :
    aztecTurningNorth M ≤ n := by
  simpa [aztecTurningNorth_def] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _

/-- Upper bound `aztecTurningEast M ≤ n`. -/
theorem aztecTurningEast_le {n : ℕ} (M : (aztecGraph n).PerfectMatching) :
    aztecTurningEast M ≤ n := by
  simpa [aztecTurningEast_def] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _

/-- Upper bound `aztecTurningSouth M ≤ n`. -/
theorem aztecTurningSouth_le {n : ℕ} (M : (aztecGraph n).PerfectMatching) :
    aztecTurningSouth M ≤ n := by
  simpa [aztecTurningSouth_def] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _

/-- Upper bound `aztecTurningWest M ≤ n`. -/
theorem aztecTurningWest_le {n : ℕ} (M : (aztecGraph n).PerfectMatching) :
    aztecTurningWest M ≤ n := by
  simpa [aztecTurningWest_def] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _

/-- Vertical slice at white column `l : Fin n`: the set of rows `j : Fin (n + 1)` whose white
vertex `white l j` is matched to a black vertex in column `l` (to its left). -/
def aztecVerticalSlice {n : ℕ} (l : Fin n) (M : (aztecGraph n).PerfectMatching) :
    Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j : Fin (n + 1) ↦
    ∃ b : Fin n, s(AztecVertex.black l.castSucc b, AztecVertex.white l j) ∈ M.edges

/-- Unfolding formula for `ProbabilityTheory.aztecVerticalSlice`. -/
theorem aztecVerticalSlice_def {n : ℕ} (l : Fin n) (M : (aztecGraph n).PerfectMatching) :
    aztecVerticalSlice l M =
      Finset.univ.filter fun j : Fin (n + 1) ↦
        ∃ b : Fin n, s(AztecVertex.black l.castSucc b, AztecVertex.white l j) ∈ M.edges := by rfl

/-- Membership characterization for `ProbabilityTheory.aztecVerticalSlice`. -/
@[simp] theorem mem_aztecVerticalSlice_iff {n : ℕ} (l : Fin n) (M : (aztecGraph n).PerfectMatching)
    (j : Fin (n + 1)) :
    j ∈ aztecVerticalSlice l M ↔
      ∃ b : Fin n, s(AztecVertex.black l.castSucc b, AztecVertex.white l j) ∈ M.edges := by
  simp [aztecVerticalSlice_def]

/-- Horizontal slice at black row `l : Fin n`: the set of columns `i : Fin (n + 1)` whose black
vertex `black i l` is matched to a white vertex in row `l` (above it). -/
def aztecHorizontalSlice {n : ℕ} (l : Fin n) (M : (aztecGraph n).PerfectMatching) :
    Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i : Fin (n + 1) ↦
    ∃ w : Fin n, s(AztecVertex.black i l, AztecVertex.white w l.castSucc) ∈ M.edges

/-- Unfolding formula for `ProbabilityTheory.aztecHorizontalSlice`. -/
theorem aztecHorizontalSlice_def {n : ℕ} (l : Fin n) (M : (aztecGraph n).PerfectMatching) :
    aztecHorizontalSlice l M =
      Finset.univ.filter fun i : Fin (n + 1) ↦
        ∃ w : Fin n, s(AztecVertex.black i l, AztecVertex.white w l.castSucc) ∈ M.edges := by rfl

/-- Membership characterization for `ProbabilityTheory.aztecHorizontalSlice`. -/
@[simp] theorem mem_aztecHorizontalSlice_iff {n : ℕ} (l : Fin n)
    (M : (aztecGraph n).PerfectMatching) (i : Fin (n + 1)) :
    i ∈ aztecHorizontalSlice l M ↔
      ∃ w : Fin n, s(AztecVertex.black i l, AztecVertex.white w l.castSucc) ∈ M.edges := by
  simp [aztecHorizontalSlice_def]

private noncomputable def aztecPartner {n : ℕ} (M : (aztecGraph n).PerfectMatching)
    (x : AztecVertex n) : AztecVertex n := (M.existsUnique_partner x).choose

private lemma aztecPartner_mem {n : ℕ} (M : (aztecGraph n).PerfectMatching) (x : AztecVertex n) :
    s(x, aztecPartner M x) ∈ M.edges := (M.existsUnique_partner x).choose_spec.1

private lemma aztecPartner_eq_of_mem {n : ℕ} (M : (aztecGraph n).PerfectMatching)
    {x y : AztecVertex n} (h : s(x, y) ∈ M.edges) : aztecPartner M x = y :=
  ((M.existsUnique_partner x).choose_spec.2 y h).symm

private lemma aztecPartner_invol {n : ℕ} (M : (aztecGraph n).PerfectMatching)
    (x : AztecVertex n) : aztecPartner M (aztecPartner M x) = x :=
  aztecPartner_eq_of_mem M (by rw [Sym2.eq_swap]; exact aztecPartner_mem M x)

private lemma aztecPartner_injective {n : ℕ} (M : (aztecGraph n).PerfectMatching) :
    Function.Injective (aztecPartner M) := Function.LeftInverse.injective (aztecPartner_invol M)

private lemma black_pair_inj {n : ℕ} :
    Function.Injective fun p : Fin (n + 1) × Fin n ↦ AztecVertex.black p.1 p.2 :=
  fun _ _ h ↦ by injection h with h1 h2; exact Prod.ext h1 h2

private lemma white_pair_inj {n : ℕ} :
    Function.Injective fun p : Fin n × Fin (n + 1) ↦ AztecVertex.white p.1 p.2 :=
  fun _ _ h ↦ by injection h with h1 h2; exact Prod.ext h1 h2

private lemma card_fin_lt {n : ℕ} (m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < m).card = m := by
  let g : Fin m → Fin n := fun k ↦ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩
  have hg : Function.Injective g := fun a b h ↦ Fin.ext (by simpa [g] using congrArg Fin.val h)
  have hEq : (Finset.univ.filter fun i : Fin n ↦ i.val < m) = Finset.univ.image g := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
  rw [hEq, Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]

private lemma card_fin_le {n : ℕ} (m : ℕ) (hm : m < n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val ≤ m).card = m + 1 := by
  have h : (Finset.univ.filter fun i : Fin n ↦ i.val ≤ m) =
      (Finset.univ.filter fun i : Fin n ↦ i.val < m + 1) := by ext i; simp
  rw [h, card_fin_lt (m + 1) hm]

/-- Every vertical slice at column `l` has exact cardinality `n - l.val`. -/
theorem card_aztecVerticalSlice {n : ℕ} (l : Fin n) (M : (aztecGraph n).PerfectMatching) :
    (aztecVerticalSlice l M).card = n - l.val := by
  classical
  let Ble : Finset (AztecVertex n) :=
    ((Finset.univ.filter fun i : Fin (n + 1) ↦ i.val ≤ l.val) ×ˢ
      (Finset.univ : Finset (Fin n))).image fun p ↦ AztecVertex.black p.1 p.2
  let Wlt : Finset (AztecVertex n) :=
    ((Finset.univ.filter fun i : Fin n ↦ i.val < l.val) ×ˢ
      (Finset.univ : Finset (Fin (n + 1)))).image fun p ↦ AztecVertex.white p.1 p.2
  let S : Finset (AztecVertex n) := Ble.image (aztecPartner M)
  have hS_card : S.card = (l.val + 1) * n := by
    rw [Finset.card_image_of_injective _ (aztecPartner_injective M),
      Finset.card_image_of_injective _ black_pair_inj, Finset.card_product,
      card_fin_le l.val (Nat.lt_succ_of_lt l.isLt), Finset.card_univ, Fintype.card_fin]
  have hWlt_card : Wlt.card = l.val * (n + 1) := by
    rw [Finset.card_image_of_injective _ white_pair_inj, Finset.card_product,
      card_fin_lt l.val (Nat.le_of_lt l.isLt), Finset.card_univ, Fintype.card_fin]
  have hsub : Wlt ⊆ S := by
    intro x hx
    simp only [Wlt, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and, and_true] at hx
    obtain ⟨⟨i', j'⟩, hi', rfl⟩ := hx; dsimp only at hi'
    have hadj := M.adj_of_mem (aztecPartner_mem M (.white i' j'))
    cases hpx : aztecPartner M (.white i' j') with
    | white _ _ => rw [hpx] at hadj; exact absurd hadj (aztecGraph_adj_white_white _ _ _ _)
    | black i j =>
      rw [hpx, aztecGraph_adj_white_black] at hadj
      refine Finset.mem_image.mpr ⟨.black i j, ?_, by rw [← hpx, aztecPartner_invol]⟩
      simp only [Ble, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true]
      exact ⟨(i, j), by dsimp only; omega, rfl⟩
  have hsdiff : S \ Wlt = (aztecVerticalSlice l M).image fun j ↦ AztecVertex.white l j := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_image, mem_aztecVerticalSlice_iff]
    constructor
    · rintro ⟨hxS, hxW⟩
      obtain ⟨y, hyBle, rfl⟩ := Finset.mem_image.mp hxS
      simp only [Ble, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true] at hyBle
      obtain ⟨⟨i, j⟩, hi_le, rfl⟩ := hyBle; dsimp only at hi_le
      have hadj := M.adj_of_mem (aztecPartner_mem M (.black i j))
      cases hpx : aztecPartner M (.black i j) with
      | black _ _ => rw [hpx] at hadj; exact absurd hadj (aztecGraph_adj_black_black _ _ _ _)
      | white i' j' =>
        rw [hpx, aztecGraph_adj_black_white] at hadj
        have hnotlt : ¬ i'.val < l.val := fun hlt ↦ hxW <| by
          rw [hpx]
          simp only [Wlt, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
            true_and, and_true]
          exact ⟨(i', j'), hlt, rfl⟩
        have hi'_eq : i' = l := Fin.ext (by omega)
        have hi_eq : i = l.castSucc := Fin.ext (by simp only [Fin.val_castSucc]; omega)
        refine ⟨j', ⟨j, ?_⟩, by rw [hi'_eq]⟩
        rw [← hi_eq, ← hi'_eq, ← hpx]; exact aztecPartner_mem M (.black i j)
    · rintro ⟨j', ⟨b, hbM⟩, rfl⟩
      refine ⟨Finset.mem_image.mpr ⟨.black l.castSucc b, ?_, aztecPartner_eq_of_mem M hbM⟩, ?_⟩
      · simp only [Ble, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and, and_true]
        exact ⟨(l.castSucc, b), le_rfl, rfl⟩
      · intro hxW
        simp only [Wlt, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and, and_true] at hxW
        obtain ⟨⟨i', _⟩, hi', heq⟩ := hxW; dsimp only at hi'
        injection heq with hi_eq _; dsimp only at hi_eq; rw [hi_eq] at hi'; exact lt_irrefl _ hi'
  have hcard : (S \ Wlt).card = (aztecVerticalSlice l M).card := by
    rw [hsdiff, Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h)]
  rw [← hcard, Finset.card_sdiff_of_subset hsub, hS_card, hWlt_card, Nat.add_mul, one_mul,
    Nat.mul_add, mul_one, Nat.add_sub_add_left]

/-- Every horizontal slice at row `l` has exact cardinality `n - l.val`. -/
theorem card_aztecHorizontalSlice {n : ℕ} (l : Fin n) (M : (aztecGraph n).PerfectMatching) :
    (aztecHorizontalSlice l M).card = n - l.val := by
  classical
  let Wle : Finset (AztecVertex n) :=
    ((Finset.univ : Finset (Fin n)) ×ˢ
      (Finset.univ.filter fun j : Fin (n + 1) ↦ j.val ≤ l.val)).image
        fun p ↦ AztecVertex.white p.1 p.2
  let Blt : Finset (AztecVertex n) :=
    ((Finset.univ : Finset (Fin (n + 1))) ×ˢ
      (Finset.univ.filter fun j : Fin n ↦ j.val < l.val)).image
        fun p ↦ AztecVertex.black p.1 p.2
  let S : Finset (AztecVertex n) := Wle.image (aztecPartner M)
  have hS_card : S.card = n * (l.val + 1) := by
    rw [Finset.card_image_of_injective _ (aztecPartner_injective M),
      Finset.card_image_of_injective _ white_pair_inj, Finset.card_product,
      Finset.card_univ, Fintype.card_fin, card_fin_le l.val (Nat.lt_succ_of_lt l.isLt)]
  have hBlt_card : Blt.card = (n + 1) * l.val := by
    rw [Finset.card_image_of_injective _ black_pair_inj, Finset.card_product,
      Finset.card_univ, Fintype.card_fin, card_fin_lt l.val (Nat.le_of_lt l.isLt)]
  have hsub : Blt ⊆ S := by
    intro x hx
    simp only [Blt, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx
    obtain ⟨⟨i, j⟩, hj, rfl⟩ := hx; dsimp only at hj
    have hadj := M.adj_of_mem (aztecPartner_mem M (.black i j))
    cases hpx : aztecPartner M (.black i j) with
    | black _ _ => rw [hpx] at hadj; exact absurd hadj (aztecGraph_adj_black_black _ _ _ _)
    | white i' j' =>
      rw [hpx, aztecGraph_adj_black_white] at hadj
      refine Finset.mem_image.mpr ⟨.white i' j', ?_, by rw [← hpx, aztecPartner_invol]⟩
      simp only [Wle, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨(i', j'), by dsimp only; omega, rfl⟩
  have hsdiff : S \ Blt = (aztecHorizontalSlice l M).image fun i ↦ AztecVertex.black i l := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_image, mem_aztecHorizontalSlice_iff]
    constructor
    · rintro ⟨hxS, hxB⟩
      obtain ⟨y, hyWle, rfl⟩ := Finset.mem_image.mp hxS
      simp only [Wle, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and] at hyWle
      obtain ⟨⟨i', j'⟩, hj'_le, rfl⟩ := hyWle; dsimp only at hj'_le
      have hadj := M.adj_of_mem (aztecPartner_mem M (.white i' j'))
      cases hpx : aztecPartner M (.white i' j') with
      | white _ _ => rw [hpx] at hadj; exact absurd hadj (aztecGraph_adj_white_white _ _ _ _)
      | black i j =>
        rw [hpx, aztecGraph_adj_white_black] at hadj
        have hnotlt : ¬ j.val < l.val := fun hlt ↦ hxB <| by
          rw [hpx]
          simp only [Blt, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨(i, j), hlt, rfl⟩
        have hj_eq : j = l := Fin.ext (by omega)
        have hj'_eq : j' = l.castSucc := Fin.ext (by simp only [Fin.val_castSucc]; omega)
        refine ⟨i, ⟨i', ?_⟩, by rw [hj_eq]⟩
        rw [← hj'_eq, ← hj_eq, ← hpx, Sym2.eq_swap]; exact aztecPartner_mem M (.white i' j')
    · rintro ⟨i, ⟨w, hwM⟩, rfl⟩
      have hwM' : s(AztecVertex.white w l.castSucc, AztecVertex.black i l) ∈ M.edges := by
        rwa [Sym2.eq_swap]
      refine ⟨Finset.mem_image.mpr ⟨.white w l.castSucc, ?_, aztecPartner_eq_of_mem M hwM'⟩, ?_⟩
      · simp only [Wle, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨(w, l.castSucc), le_rfl, rfl⟩
      · intro hxB
        simp only [Blt, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and] at hxB
        obtain ⟨⟨_, j⟩, hj, heq⟩ := hxB; dsimp only at hj
        injection heq with _ hj_eq; dsimp only at hj_eq; rw [hj_eq] at hj; exact lt_irrefl _ hj
  have hcard : (S \ Blt).card = (aztecHorizontalSlice l M).card := by
    rw [hsdiff, Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h)]
  rw [← hcard, Finset.card_sdiff_of_subset hsub, hS_card, hBlt_card, Nat.mul_add, mul_one,
    Nat.add_mul, one_mul, Nat.add_sub_add_left]

private lemma path_matching_count {n : ℕ} (f : Fin n → Fin (n + 1)) (hf : Function.Injective f)
    (hstep : ∀ k : Fin n, f k = k.castSucc ∨ f k = k.succ) (j₀ : Fin (n + 1))
    (hj₀ : j₀ ∉ Finset.univ.image f) :
    (Finset.univ.filter fun k : Fin n ↦ f k = k.castSucc).card = j₀.val := by
  have hmem : ∀ y : Fin (n + 1), y ≠ j₀ → y ∈ Finset.univ.image f := by
    have hsub : Finset.univ.image f ⊆ Finset.univ.erase j₀ :=
      fun y hy ↦ Finset.mem_erase.mpr ⟨fun h ↦ hj₀ (h ▸ hy), Finset.mem_univ y⟩
    have hcard : (Finset.univ.image f).card = (Finset.univ.erase j₀).card := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]; omega
    intro y hy
    rw [Finset.eq_of_subset_of_card_le hsub hcard.ge]
    exact Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩
  have hlt : ∀ k : Fin n, k.val < j₀.val → f k = k.castSucc := by
    intro k; induction hk : k.val using Nat.strong_induction_on generalizing k with
    | ind m ih =>
      intro hmj
      have hne : k.castSucc ≠ j₀ := fun h ↦ by
        have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; omega
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (hmem k.castSucc hne)
      rcases hstep r with hr' | hr'
      · have hkr : r = k := Fin.ext (by
          have := congrArg Fin.val (hr'.symm.trans hr); simpa using this)
        rwa [← hkr]
      · have hval : r.val + 1 = k.val := by
          have := congrArg Fin.val (hr'.symm.trans hr); simpa using this
        have hbad := congrArg Fin.val ((ih r.val (by omega) r rfl (by omega)).symm.trans hr)
        simp only [Fin.val_castSucc] at hbad; omega
  have hge : ∀ k : Fin n, j₀.val ≤ k.val → f k = k.succ := by
    intro k; induction hd : n - 1 - k.val using Nat.strong_induction_on generalizing k with
    | ind d ih =>
      intro hjk
      have hne : k.succ ≠ j₀ := fun h ↦ by
        have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (hmem k.succ hne)
      rcases hstep r with hr' | hr'
      · have hval : r.val = k.val + 1 := by
          have := congrArg Fin.val (hr'.symm.trans hr); simpa using this
        have hih := ih (n - 1 - r.val) (by omega) r rfl (by omega)
        have hbad := congrArg Fin.val (hih.symm.trans hr)
        simp only [Fin.val_succ] at hbad; omega
      · have hkr : r = k := Fin.ext (by
          have := congrArg Fin.val (hr'.symm.trans hr); simpa using this)
        rwa [← hkr]
  have hfil : (Finset.univ.filter fun k : Fin n ↦ f k = k.castSucc) =
      Finset.univ.filter fun k : Fin n ↦ k.val < j₀.val := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hfk ↦ ?_, hlt k⟩; by_contra h
    have hbad := congrArg Fin.val (hfk.symm.trans (hge k (by omega)))
    simp only [Fin.val_castSucc, Fin.val_succ] at hbad; omega
  rw [hfil, card_fin_lt j₀.val (Nat.le_of_lt_succ j₀.isLt)]

private lemma boundary_path_count {n : ℕ} (M : (aztecGraph n).PerfectMatching)
    (src : Fin n → AztecVertex n) (hsrc : Function.Injective src)
    (dst : Fin (n + 1) → AztecVertex n) (hdst : Function.Injective dst)
    (hstep : ∀ k : Fin n, ∃ j : Fin (n + 1),
      aztecPartner M (src k) = dst j ∧ (j = k.castSucc ∨ j = k.succ))
    (j₀ : Fin (n + 1)) (hj₀ : ∀ k : Fin n, aztecPartner M (src k) ≠ dst j₀) :
    (Finset.univ.filter fun k : Fin n ↦ s(src k, dst k.castSucc) ∈ M.edges).card = j₀.val := by
  classical
  let f : Fin n → Fin (n + 1) := fun k ↦ (hstep k).choose
  have hf : ∀ k, aztecPartner M (src k) = dst (f k) ∧ (f k = k.castSucc ∨ f k = k.succ) :=
    fun k ↦ (hstep k).choose_spec
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦
    hsrc (aztecPartner_injective M (by rw [(hf k₁).1, (hf k₂).1, h]))
  have hj₀_notmem : j₀ ∉ Finset.univ.image f := by
    intro hm; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
    exact hj₀ k (by rw [(hf k).1, hk])
  rw [← path_matching_count f hf_inj (fun k ↦ (hf k).2) j₀ hj₀_notmem]
  congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ hdst ((hf k).1.symm.trans (aztecPartner_eq_of_mem M h)),
    fun h ↦ by rw [← h, ← (hf k).1]; exact aztecPartner_mem M (src k)⟩

private lemma erase_of_sdiff_card_one {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α} {a₀ b₀ : α} (hcomp : Finset.univ \ S = {a₀}) (ha : a₀ = b₀) :
    S = Finset.univ.erase b₀ := by
  rw [← ha]; ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro hx hx_eq
    have hmem : a₀ ∈ Finset.univ \ S := by rw [hcomp]; exact Finset.mem_singleton_self _
    rw [← hx_eq] at hmem
    exact (Finset.mem_sdiff.mp hmem).2 hx
  · intro hne; by_contra hx
    have hmem : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
    rw [hcomp, Finset.mem_singleton] at hmem; exact hne hmem

/-- The rightmost vertical slice is the singleton `{aztecTurningEast M}`. -/
theorem aztecVerticalSlice_last {n : ℕ} (hn : 0 < n) (M : (aztecGraph n).PerfectMatching) :
    aztecVerticalSlice ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ M =
      {⟨aztecTurningEast M, Nat.lt_succ_of_le (aztecTurningEast_le M)⟩} := by
  classical
  set l : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hcard : (aztecVerticalSlice l M).card = 1 := by
    rw [card_aztecVerticalSlice]; dsimp [l]; omega
  obtain ⟨j₀, hj₀eq⟩ := Finset.card_eq_one.mp hcard
  have hcount : aztecTurningEast M = j₀.val := by
    rw [aztecTurningEast_def]
    have h := boundary_path_count M
      (fun b ↦ AztecVertex.black (Fin.last n) b) (fun _ _ h ↦ by injection h)
      (fun j ↦ AztecVertex.white l j) (fun _ _ h ↦ by injection h)
      (fun b ↦ by
        have hadj := M.adj_of_mem (aztecPartner_mem M (.black (Fin.last n) b))
        cases hpx : aztecPartner M (.black (Fin.last n) b) with
        | black _ _ => rw [hpx] at hadj; exact absurd hadj (aztecGraph_adj_black_black _ _ _ _)
        | white i' j' =>
          rw [hpx, aztecGraph_adj_black_white] at hadj
          have hi' : i' = l := Fin.ext (by dsimp [l]; simp only [Fin.val_last] at hadj; omega)
          exact ⟨j', by rw [hi'], hadj.2.imp Fin.ext Fin.ext⟩)
      j₀ (fun b hb ↦ by
        obtain ⟨b', hb'M⟩ := (mem_aztecVerticalSlice_iff l M j₀).mp
          (by rw [hj₀eq]; exact Finset.mem_singleton_self _)
        have h1 : s(AztecVertex.black (Fin.last n) b, AztecVertex.white l j₀) ∈ M.edges := by
          rw [← hb]; exact aztecPartner_mem M (.black (Fin.last n) b)
        have hEq := M.eq_of_mem_of_mem h1 hb'M (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
        rw [sym2_black_white_eq_iff] at hEq
        have hv := congrArg Fin.val hEq.1; simp only [Fin.val_last, Fin.val_castSucc, l] at hv
        omega)
    rw [← h]; congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hNE : aztecNEEdge l b =
        s(AztecVertex.black (Fin.last n) b, AztecVertex.white l b.castSucc) := by
      rw [aztecNEEdge_def, Sym2.eq_swap,
        show l.succ = Fin.last n from Fin.ext (by dsimp [l]; omega)]
    exact iff_of_eq (congrArg (· ∈ M.edges) hNE)
  rw [hj₀eq]; congr 1; exact Fin.ext hcount.symm

/-- The leftmost vertical slice is `Finset.univ.erase (aztecTurningWest M)`. -/
theorem aztecVerticalSlice_zero {n : ℕ} (hn : 0 < n) (M : (aztecGraph n).PerfectMatching) :
    aztecVerticalSlice ⟨0, hn⟩ M =
      Finset.univ.erase ⟨aztecTurningWest M, Nat.lt_succ_of_le (aztecTurningWest_le M)⟩ := by
  classical
  set l : Fin n := ⟨0, hn⟩
  have hcomp : (Finset.univ \ aztecVerticalSlice l M).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      card_aztecVerticalSlice]; dsimp [l]; omega
  obtain ⟨j₀, hj₀eq⟩ := Finset.card_eq_one.mp hcomp
  have hj₀not : j₀ ∉ aztecVerticalSlice l M :=
    (Finset.mem_sdiff.mp (by rw [hj₀eq]; exact Finset.mem_singleton_self _)).2
  have hl0 : l.castSucc = (0 : Fin (n + 1)) := Fin.ext rfl
  have hcount : aztecTurningWest M = j₀.val := by
    rw [aztecTurningWest_def]
    have h := boundary_path_count M
      (fun b ↦ AztecVertex.black 0 b) (fun _ _ h ↦ by injection h)
      (fun j ↦ AztecVertex.white l j) (fun _ _ h ↦ by injection h)
      (fun b ↦ by
        have hadj := M.adj_of_mem (aztecPartner_mem M (.black 0 b))
        cases hpx : aztecPartner M (.black 0 b) with
        | black _ _ => rw [hpx] at hadj; exact absurd hadj (aztecGraph_adj_black_black _ _ _ _)
        | white i' j' =>
          rw [hpx, aztecGraph_adj_black_white] at hadj
          have hi' : i' = l := Fin.ext (by dsimp [l]; simp only [Fin.val_zero] at hadj; omega)
          exact ⟨j', by rw [hi'], hadj.2.imp Fin.ext Fin.ext⟩)
      j₀ (fun b hb ↦ hj₀not <| (mem_aztecVerticalSlice_iff l M j₀).mpr
        ⟨b, by rw [hl0, ← hb]; exact aztecPartner_mem M (.black 0 b)⟩)
    rw [← h]; congr 1
  exact erase_of_sdiff_card_one hj₀eq (Fin.ext hcount.symm)

/-- The top horizontal slice is `Finset.univ.erase (aztecTurningNorth M)`. -/
theorem aztecHorizontalSlice_zero {n : ℕ} (hn : 0 < n) (M : (aztecGraph n).PerfectMatching) :
    aztecHorizontalSlice ⟨0, hn⟩ M =
      Finset.univ.erase ⟨aztecTurningNorth M, Nat.lt_succ_of_le (aztecTurningNorth_le M)⟩ := by
  classical
  set l : Fin n := ⟨0, hn⟩
  have hcomp : (Finset.univ \ aztecHorizontalSlice l M).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      card_aztecHorizontalSlice]; dsimp [l]; omega
  obtain ⟨i₀, hi₀eq⟩ := Finset.card_eq_one.mp hcomp
  have hi₀not : i₀ ∉ aztecHorizontalSlice l M :=
    (Finset.mem_sdiff.mp (by rw [hi₀eq]; exact Finset.mem_singleton_self _)).2
  have hl0 : l.castSucc = (0 : Fin (n + 1)) := Fin.ext rfl
  have hcount : aztecTurningNorth M = i₀.val := by
    rw [aztecTurningNorth_def]
    have h := boundary_path_count M
      (fun w ↦ AztecVertex.white w 0) (fun _ _ h ↦ by injection h)
      (fun i ↦ AztecVertex.black i l) (fun _ _ h ↦ by injection h)
      (fun w ↦ by
        have hadj := M.adj_of_mem (aztecPartner_mem M (.white w 0))
        cases hpx : aztecPartner M (.white w 0) with
        | white _ _ => rw [hpx] at hadj; exact absurd hadj (aztecGraph_adj_white_white _ _ _ _)
        | black i j =>
          rw [hpx, aztecGraph_adj_white_black] at hadj
          have hj : j = l := Fin.ext (by dsimp [l]; simp only [Fin.val_zero] at hadj; omega)
          exact ⟨i, by rw [hj], hadj.1.imp Fin.ext Fin.ext⟩)
      i₀ (fun w hw ↦ hi₀not <| (mem_aztecHorizontalSlice_iff l M i₀).mpr
        ⟨w, by rw [hl0, Sym2.eq_swap, ← hw]; exact aztecPartner_mem M (.white w 0)⟩)
    rw [← h]; congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hNW : aztecNWEdge w l = s(AztecVertex.white w 0, AztecVertex.black w.castSucc l) := by
      rw [aztecNWEdge_def, Sym2.eq_swap, hl0]
    exact iff_of_eq (congrArg (· ∈ M.edges) hNW)
  exact erase_of_sdiff_card_one hi₀eq (Fin.ext hcount.symm)

/-- The bottom horizontal slice is the singleton `{aztecTurningSouth M}`. -/
theorem aztecHorizontalSlice_last {n : ℕ} (hn : 0 < n) (M : (aztecGraph n).PerfectMatching) :
    aztecHorizontalSlice ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ M =
      {⟨aztecTurningSouth M, Nat.lt_succ_of_le (aztecTurningSouth_le M)⟩} := by
  classical
  set l : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hcard : (aztecHorizontalSlice l M).card = 1 := by
    rw [card_aztecHorizontalSlice]; dsimp [l]; omega
  obtain ⟨i₀, hi₀eq⟩ := Finset.card_eq_one.mp hcard
  have hcount : aztecTurningSouth M = i₀.val := by
    rw [aztecTurningSouth_def]
    have h := boundary_path_count M
      (fun w ↦ AztecVertex.white w (Fin.last n)) (fun _ _ h ↦ by injection h)
      (fun i ↦ AztecVertex.black i l) (fun _ _ h ↦ by injection h)
      (fun w ↦ by
        have hadj := M.adj_of_mem (aztecPartner_mem M (.white w (Fin.last n)))
        cases hpx : aztecPartner M (.white w (Fin.last n)) with
        | white _ _ => rw [hpx] at hadj; exact absurd hadj (aztecGraph_adj_white_white _ _ _ _)
        | black i j =>
          rw [hpx, aztecGraph_adj_white_black] at hadj
          have hj : j = l := Fin.ext (by dsimp [l]; simp only [Fin.val_last] at hadj; omega)
          exact ⟨i, by rw [hj], hadj.1.imp Fin.ext Fin.ext⟩)
      i₀ (fun w hw ↦ by
        obtain ⟨w', hw'M⟩ := (mem_aztecHorizontalSlice_iff l M i₀).mp
          (by rw [hi₀eq]; exact Finset.mem_singleton_self _)
        have h1 : s(AztecVertex.black i₀ l, AztecVertex.white w (Fin.last n)) ∈ M.edges := by
          rw [Sym2.eq_swap, ← hw]; exact aztecPartner_mem M (.white w (Fin.last n))
        have hEq := M.eq_of_mem_of_mem h1 hw'M (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        rw [sym2_black_white_eq_iff] at hEq
        have hv := congrArg Fin.val hEq.2.2.2; simp only [Fin.val_last, Fin.val_castSucc, l] at hv
        omega)
    rw [← h]; congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hSW : aztecSWEdge w l =
        s(AztecVertex.white w (Fin.last n), AztecVertex.black w.castSucc l) := by
      rw [aztecSWEdge_def, Sym2.eq_swap,
        show l.succ = Fin.last n from Fin.ext (by dsimp [l]; omega)]
    exact iff_of_eq (congrArg (· ∈ M.edges) hSW)
  rw [hi₀eq]; congr 1; exact Fin.ext hcount.symm

/-- Scaling the face weights `(a i j, b i j)` of column `i` by `s i` scales the dimer weight of
every perfect matching `M` by the matching-independent factor `∏ i, (s i) ^ (n - i.val)`. -/
theorem dimerWeight_aztecStdWeight_colScale {n : ℕ} (a b : Fin n → Fin n → ℝ) (s : Fin n → ℝ)
    (M : (aztecGraph n).PerfectMatching) :
    dimerWeight (aztecStdWeight (fun i j ↦ s i * a i j) (fun i j ↦ s i * b i j)) M.edges =
      (∏ i : Fin n, s i ^ (n - i.val)) * dimerWeight (aztecStdWeight a b) M.edges := by
  classical
  let whiteEdge (p : Fin n × Fin (n + 1)) : Sym2 (AztecVertex n) :=
    s(aztecPartner M (.white p.1 p.2), .white p.1 p.2)
  have hwe_inj : Function.Injective whiteEdge := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have h1 : AztecVertex.white i₁ j₁ ∈ whiteEdge (i₂, j₂) := by
      rw [← h]; exact Sym2.mem_mk_right _ _
    rcases Sym2.mem_iff.mp h1 with hbk | hwh
    · have hadj := M.adj_of_mem (aztecPartner_mem M (.white i₂ j₂))
      rw [← hbk] at hadj; exact absurd hadj (aztecGraph_adj_white_white _ _ _ _)
    · injection hwh with hi hj; exact Prod.ext hi hj
  have hwe_img : Finset.univ.image whiteEdge = M.edges := by
    ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, rfl⟩
      dsimp only [whiteEdge]; rw [Sym2.eq_swap]; exact aztecPartner_mem M (.white p.1 p.2)
    · intro heM; have heG := M.mem_edgeSet heM
      induction e using Sym2.ind with
      | _ u v =>
        rw [(aztecGraph n).mem_edgeSet] at heG
        cases u with
        | black ib jb =>
          cases v with
          | black _ _ => exact absurd heG (aztecGraph_adj_black_black _ _ _ _)
          | white iw jw =>
            refine ⟨(iw, jw), ?_⟩
            have hswap : s(AztecVertex.white iw jw, AztecVertex.black ib jb) ∈ M.edges := by
              rwa [Sym2.eq_swap]
            dsimp only [whiteEdge]; rw [aztecPartner_eq_of_mem M hswap]
        | white iw jw =>
          cases v with
          | white _ _ => exact absurd heG (aztecGraph_adj_white_white _ _ _ _)
          | black ib jb =>
            refine ⟨(iw, jw), ?_⟩
            dsimp only [whiteEdge]; rw [aztecPartner_eq_of_mem M heM, Sym2.eq_swap]
  have hprod_eq : ∀ (w : Sym2 (AztecVertex n) → ℝ),
      dimerWeight w M.edges = ∏ i : Fin n, ∏ j : Fin (n + 1), w (whiteEdge (i, j)) := fun w ↦ by
    rw [dimerWeight_def, ← hwe_img, Finset.prod_image (fun p _ q _ h ↦ hwe_inj h),
      Fintype.prod_prod_type]
  rw [hprod_eq, hprod_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hfactor : ∀ j : Fin (n + 1),
      aztecStdWeight (fun i j ↦ s i * a i j) (fun i j ↦ s i * b i j) (whiteEdge (i, j)) =
        (if j ∈ aztecVerticalSlice i M then s i else 1) *
          aztecStdWeight a b (whiteEdge (i, j)) := by
    intro j; have hadj := M.adj_of_mem (aztecPartner_mem M (.white i j))
    dsimp only [whiteEdge]
    cases hpx : aztecPartner M (.white i j) with
    | white _ _ => rw [hpx] at hadj; exact absurd hadj (aztecGraph_adj_white_white _ _ _ _)
    | black ib jb =>
      rw [hpx, aztecGraph_adj_white_black] at hadj
      rcases hadj.1 with hi_eq | hi_eq
      · have hib : ib = i.castSucc := Fin.ext hi_eq
        have hjmem : j ∈ aztecVerticalSlice i M := by
          rw [mem_aztecVerticalSlice_iff]
          exact ⟨jb, by
            rw [← hib, ← hpx, Sym2.eq_swap]; exact aztecPartner_mem M (.white i j)⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjmem h), aztecStdWeight_black_white,
          aztecStdWeight_black_white]
        rcases hadj.2 with hj_eq | hj_eq <;> simp [hi_eq, hj_eq]
      · have hnotmem : j ∉ aztecVerticalSlice i M := by
          rw [mem_aztecVerticalSlice_iff]; rintro ⟨jb', hM'⟩
          have hEq := aztecPartner_eq_of_mem M
            (by rwa [Sym2.eq_swap] : s(AztecVertex.white i j, _) ∈ M.edges)
          rw [hpx] at hEq; injection hEq with h1 _
          have hval := congrArg Fin.val h1; simp only [Fin.val_castSucc] at hval; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotmem), one_mul, aztecStdWeight_black_white,
          aztecStdWeight_black_white]
        have hne : ib.val ≠ i.val := by omega
        simp [hne]
  rw [Finset.prod_congr rfl (fun j _ ↦ hfactor j), Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter, card_aztecVerticalSlice]

/-- Column scaling multiplies the Aztec diamond partition function by
`∏ i, (s i) ^ (n - i.val)`. -/
theorem aztecPartitionFn_colScale {n : ℕ} (a b : Fin n → Fin n → ℝ) (s : Fin n → ℝ) :
    aztecPartitionFn n (fun i j ↦ s i * a i j) (fun i j ↦ s i * b i j) =
      (∏ i : Fin n, s i ^ (n - i.val)) * aztecPartitionFn n a b := by
  simp_rw [aztecPartitionFn_def, dimerPartitionFn_def, dimerWeight_aztecStdWeight_colScale,
    ← Finset.mul_sum]

/-- Column scaling by nonzero factors preserves Aztec diamond dimer probabilities. -/
theorem aztecDimerProb_colScale {n : ℕ} (a b : Fin n → Fin n → ℝ) {s : Fin n → ℝ}
    (hs : ∀ i, s i ≠ 0) (M : (aztecGraph n).PerfectMatching) :
    aztecDimerProb n (fun i j ↦ s i * a i j) (fun i j ↦ s i * b i j) M =
      aztecDimerProb n a b M := by
  have hprod : ∏ i : Fin n, s i ^ (n - i.val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hs i)
  rw [aztecDimerProb_def, aztecDimerProb_def, dimerProb_def, dimerProb_def,
    dimerWeight_aztecStdWeight_colScale, ← aztecPartitionFn_def, ← aztecPartitionFn_def,
    aztecPartitionFn_colScale, mul_div_mul_left _ _ hprod]

/-- Column scaling by nonzero factors preserves the Aztec diamond dimer probability measure. -/
theorem aztecDimerMeasure_colScale {n : ℕ} (a b : Fin n → Fin n → ℝ) {s : Fin n → ℝ}
    (hs : ∀ i, s i ≠ 0) :
    aztecDimerMeasure n (fun i j ↦ s i * a i j) (fun i j ↦ s i * b i j) =
      aztecDimerMeasure n a b := by
  simp_rw [aztecDimerMeasure_def, dimerMeasure_def]
  congr 1; ext M; congr 1
  rw [← aztecDimerProb_def, ← aztecDimerProb_def, aztecDimerProb_colScale a b hs M]

end TurningPointsAndSlices

section ShuffleWeights

/-- Finite downshuffle update for the northwest face weights `a`, reducing size `n + 1` to `n`. -/
noncomputable def aztecDownshuffleA {n : ℕ} (a b : Fin (n + 1) → Fin (n + 1) → ℝ)
    (i j : Fin n) : ℝ :=
  (a i.castSucc j.castSucc / (a i.castSucc j.castSucc + b i.castSucc j.castSucc)) *
    (a i.succ j.castSucc + b i.succ j.castSucc)

/-- Finite downshuffle update for the southwest face weights `b`, reducing size `n + 1` to `n`. -/
noncomputable def aztecDownshuffleB {n : ℕ} (a b : Fin (n + 1) → Fin (n + 1) → ℝ)
    (i j : Fin n) : ℝ :=
  (b i.castSucc j.succ / (a i.castSucc j.succ + b i.castSucc j.succ)) *
    (a i.succ j.succ + b i.succ j.succ)

/-- Unfolding formula for `ProbabilityTheory.aztecDownshuffleA`. -/
theorem aztecDownshuffleA_def {n : ℕ} (a b : Fin (n + 1) → Fin (n + 1) → ℝ) :
    aztecDownshuffleA a b = fun i j ↦
      (a i.castSucc j.castSucc / (a i.castSucc j.castSucc + b i.castSucc j.castSucc)) *
        (a i.succ j.castSucc + b i.succ j.castSucc) := by rfl

/-- Unfolding formula for `ProbabilityTheory.aztecDownshuffleB`. -/
theorem aztecDownshuffleB_def {n : ℕ} (a b : Fin (n + 1) → Fin (n + 1) → ℝ) :
    aztecDownshuffleB a b = fun i j ↦
      (b i.castSucc j.succ / (a i.castSucc j.succ + b i.castSucc j.succ)) *
        (a i.succ j.succ + b i.succ j.succ) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.aztecDownshuffleA`. -/
@[simp] theorem aztecDownshuffleA_apply {n : ℕ} (a b : Fin (n + 1) → Fin (n + 1) → ℝ)
    (i j : Fin n) :
    aztecDownshuffleA a b i j =
      (a i.castSucc j.castSucc / (a i.castSucc j.castSucc + b i.castSucc j.castSucc)) *
        (a i.succ j.castSucc + b i.succ j.castSucc) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.aztecDownshuffleB`. -/
@[simp] theorem aztecDownshuffleB_apply {n : ℕ} (a b : Fin (n + 1) → Fin (n + 1) → ℝ)
    (i j : Fin n) :
    aztecDownshuffleB a b i j =
      (b i.castSucc j.succ / (a i.castSucc j.succ + b i.castSucc j.succ)) *
        (a i.succ j.succ + b i.succ j.succ) := by rfl

/-- Strict positivity of `aztecDownshuffleA` under strictly positive weights. -/
theorem aztecDownshuffleA_pos {n : ℕ} {a b : Fin (n + 1) → Fin (n + 1) → ℝ}
    (ha : ∀ i j, 0 < a i j) (hb : ∀ i j, 0 < b i j) (i j : Fin n) :
    0 < aztecDownshuffleA a b i j := by
  rw [aztecDownshuffleA_apply]
  exact mul_pos (div_pos (ha _ _) (add_pos (ha _ _) (hb _ _))) (add_pos (ha _ _) (hb _ _))

/-- Strict positivity of `aztecDownshuffleB` under strictly positive weights. -/
theorem aztecDownshuffleB_pos {n : ℕ} {a b : Fin (n + 1) → Fin (n + 1) → ℝ}
    (ha : ∀ i j, 0 < a i j) (hb : ∀ i j, 0 < b i j) (i j : Fin n) :
    0 < aztecDownshuffleB a b i j := by
  rw [aztecDownshuffleB_apply]
  exact mul_pos (div_pos (hb _ _) (add_pos (ha _ _) (hb _ _))) (add_pos (ha _ _) (hb _ _))

/-- Full-plane downshuffle birational weight map on `ℤ²`. -/
noncomputable def aztecFullDownshuffle (ab : (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ)) :
    (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ) :=
  (fun i j ↦ (ab.1 i j / (ab.1 i j + ab.2 i j)) * (ab.1 (i + 1) j + ab.2 (i + 1) j),
   fun i j ↦ (ab.2 i (j + 1) / (ab.1 i (j + 1) + ab.2 i (j + 1))) *
     (ab.1 (i + 1) (j + 1) + ab.2 (i + 1) (j + 1)))

/-- Full-plane upshuffle birational weight map on `ℤ²`. -/
noncomputable def aztecFullUpshuffle (ab : (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ)) :
    (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ) :=
  (fun i j ↦ (ab.1 i j / (ab.1 i j + ab.2 i (j - 1))) *
     (ab.1 (i - 1) j + ab.2 (i - 1) (j - 1)),
   fun i j ↦ (ab.2 i (j - 1) / (ab.1 i j + ab.2 i (j - 1))) *
     (ab.1 (i - 1) j + ab.2 (i - 1) (j - 1)))

/-- Unfolding formula for `ProbabilityTheory.aztecFullDownshuffle`. -/
theorem aztecFullDownshuffle_def (ab : (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ)) :
    aztecFullDownshuffle ab =
      (fun i j ↦ (ab.1 i j / (ab.1 i j + ab.2 i j)) * (ab.1 (i + 1) j + ab.2 (i + 1) j),
       fun i j ↦ (ab.2 i (j + 1) / (ab.1 i (j + 1) + ab.2 i (j + 1))) *
         (ab.1 (i + 1) (j + 1) + ab.2 (i + 1) (j + 1))) := by rfl

/-- Unfolding formula for `ProbabilityTheory.aztecFullUpshuffle`. -/
theorem aztecFullUpshuffle_def (ab : (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ)) :
    aztecFullUpshuffle ab =
      (fun i j ↦ (ab.1 i j / (ab.1 i j + ab.2 i (j - 1))) *
         (ab.1 (i - 1) j + ab.2 (i - 1) (j - 1)),
       fun i j ↦ (ab.2 i (j - 1) / (ab.1 i j + ab.2 i (j - 1))) *
         (ab.1 (i - 1) j + ab.2 (i - 1) (j - 1))) := by rfl

/-- First coordinate evaluation of `ProbabilityTheory.aztecFullDownshuffle`. -/
@[simp] theorem aztecFullDownshuffle_fst_apply (a b : ℤ → ℤ → ℝ) (i j : ℤ) :
    (aztecFullDownshuffle (a, b)).1 i j =
      (a i j / (a i j + b i j)) * (a (i + 1) j + b (i + 1) j) := by rfl

/-- Second coordinate evaluation of `ProbabilityTheory.aztecFullDownshuffle`. -/
@[simp] theorem aztecFullDownshuffle_snd_apply (a b : ℤ → ℤ → ℝ) (i j : ℤ) :
    (aztecFullDownshuffle (a, b)).2 i j =
      (b i (j + 1) / (a i (j + 1) + b i (j + 1))) *
        (a (i + 1) (j + 1) + b (i + 1) (j + 1)) := by rfl

/-- First coordinate evaluation of `ProbabilityTheory.aztecFullUpshuffle`. -/
@[simp] theorem aztecFullUpshuffle_fst_apply (a b : ℤ → ℤ → ℝ) (i j : ℤ) :
    (aztecFullUpshuffle (a, b)).1 i j =
      (a i j / (a i j + b i (j - 1))) * (a (i - 1) j + b (i - 1) (j - 1)) := by rfl

/-- Second coordinate evaluation of `ProbabilityTheory.aztecFullUpshuffle`. -/
@[simp] theorem aztecFullUpshuffle_snd_apply (a b : ℤ → ℤ → ℝ) (i j : ℤ) :
    (aztecFullUpshuffle (a, b)).2 i j =
      (b i (j - 1) / (a i j + b i (j - 1))) * (a (i - 1) j + b (i - 1) (j - 1)) := by rfl

/-- `aztecFullDownshuffle` preserves strict positivity of weights on `ℤ²`. -/
theorem aztecFullDownshuffle_pos {a b : ℤ → ℤ → ℝ}
    (ha : ∀ i j, 0 < a i j) (hb : ∀ i j, 0 < b i j) :
    (∀ i j, 0 < (aztecFullDownshuffle (a, b)).1 i j) ∧
      (∀ i j, 0 < (aztecFullDownshuffle (a, b)).2 i j) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [aztecFullDownshuffle_fst_apply]
    exact mul_pos (div_pos (ha _ _) (add_pos (ha _ _) (hb _ _))) (add_pos (ha _ _) (hb _ _))
  · rw [aztecFullDownshuffle_snd_apply]
    exact mul_pos (div_pos (hb _ _) (add_pos (ha _ _) (hb _ _))) (add_pos (ha _ _) (hb _ _))

/-- `aztecFullUpshuffle` preserves strict positivity of weights on `ℤ²`. -/
theorem aztecFullUpshuffle_pos {a b : ℤ → ℤ → ℝ}
    (ha : ∀ i j, 0 < a i j) (hb : ∀ i j, 0 < b i j) :
    (∀ i j, 0 < (aztecFullUpshuffle (a, b)).1 i j) ∧
      (∀ i j, 0 < (aztecFullUpshuffle (a, b)).2 i j) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [aztecFullUpshuffle_fst_apply]
    exact mul_pos (div_pos (ha _ _) (add_pos (ha _ _) (hb _ _))) (add_pos (ha _ _) (hb _ _))
  · rw [aztecFullUpshuffle_snd_apply]
    exact mul_pos (div_pos (hb _ _) (add_pos (ha _ _) (hb _ _))) (add_pos (ha _ _) (hb _ _))

/-- On strictly positive full-plane weights, `aztecFullUpshuffle` is a left inverse to
`aztecFullDownshuffle`. -/
theorem aztecFullUpshuffle_downshuffle {a b : ℤ → ℤ → ℝ}
    (ha : ∀ i j, 0 < a i j) (hb : ∀ i j, 0 < b i j) :
    aztecFullUpshuffle (aztecFullDownshuffle (a, b)) = (a, b) := by
  have hsum : ∀ i j : ℤ,
      (aztecFullDownshuffle (a, b)).1 i j + (aztecFullDownshuffle (a, b)).2 i (j - 1) =
        a (i + 1) j + b (i + 1) j := fun i j ↦ by
    rw [aztecFullDownshuffle_fst_apply, aztecFullDownshuffle_snd_apply, sub_add_cancel]
    have hne : a i j + b i j ≠ 0 := (add_pos (ha i j) (hb i j)).ne'
    field_simp
  refine Prod.ext (funext fun i ↦ funext fun j ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
  · change (aztecFullUpshuffle ((aztecFullDownshuffle (a, b)).1,
      (aztecFullDownshuffle (a, b)).2)).1 i j = a i j
    rw [aztecFullUpshuffle_fst_apply, hsum i j, hsum (i - 1) j, sub_add_cancel,
      aztecFullDownshuffle_fst_apply]
    have h1 : a i j + b i j ≠ 0 := (add_pos (ha i j) (hb i j)).ne'
    have h2 : a (i + 1) j + b (i + 1) j ≠ 0 := (add_pos (ha (i + 1) j) (hb (i + 1) j)).ne'
    field_simp
  · change (aztecFullUpshuffle ((aztecFullDownshuffle (a, b)).1,
      (aztecFullDownshuffle (a, b)).2)).2 i j = b i j
    rw [aztecFullUpshuffle_snd_apply, hsum i j, hsum (i - 1) j, sub_add_cancel,
      aztecFullDownshuffle_snd_apply, sub_add_cancel]
    have h1 : a i j + b i j ≠ 0 := (add_pos (ha i j) (hb i j)).ne'
    have h2 : a (i + 1) j + b (i + 1) j ≠ 0 := (add_pos (ha (i + 1) j) (hb (i + 1) j)).ne'
    field_simp

/-- On strictly positive full-plane weights, `aztecFullDownshuffle` is a left inverse to
`aztecFullUpshuffle`. -/
theorem aztecFullDownshuffle_upshuffle {a b : ℤ → ℤ → ℝ}
    (ha : ∀ i j, 0 < a i j) (hb : ∀ i j, 0 < b i j) :
    aztecFullDownshuffle (aztecFullUpshuffle (a, b)) = (a, b) := by
  have hsum : ∀ i j : ℤ,
      (aztecFullUpshuffle (a, b)).1 i j + (aztecFullUpshuffle (a, b)).2 i j =
        a (i - 1) j + b (i - 1) (j - 1) := fun i j ↦ by
    rw [aztecFullUpshuffle_fst_apply, aztecFullUpshuffle_snd_apply]
    have hne : a i j + b i (j - 1) ≠ 0 := (add_pos (ha i j) (hb i (j - 1))).ne'
    field_simp
  refine Prod.ext (funext fun i ↦ funext fun j ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
  · change (aztecFullDownshuffle ((aztecFullUpshuffle (a, b)).1,
      (aztecFullUpshuffle (a, b)).2)).1 i j = a i j
    rw [aztecFullDownshuffle_fst_apply, hsum i j, hsum (i + 1) j, add_sub_cancel_right,
      aztecFullUpshuffle_fst_apply]
    have h1 : a i j + b i (j - 1) ≠ 0 := (add_pos (ha i j) (hb i (j - 1))).ne'
    have h2 : a (i - 1) j + b (i - 1) (j - 1) ≠ 0 :=
      (add_pos (ha (i - 1) j) (hb (i - 1) (j - 1))).ne'
    field_simp
  · have h1 : a i (j + 1) + b i j ≠ 0 := (add_pos (ha i (j + 1)) (hb i j)).ne'
    have h2 : a (i - 1) (j + 1) + b (i - 1) j ≠ 0 :=
      (add_pos (ha (i - 1) (j + 1)) (hb (i - 1) j)).ne'
    change (aztecFullDownshuffle ((aztecFullUpshuffle (a, b)).1,
      (aztecFullUpshuffle (a, b)).2)).2 i j = b i j
    rw [aztecFullDownshuffle_snd_apply, hsum i (j + 1), hsum (i + 1) (j + 1),
      add_sub_cancel_right, add_sub_cancel_right, aztecFullUpshuffle_snd_apply,
      add_sub_cancel_right]
    field_simp

end ShuffleWeights
end ProbabilityTheory
