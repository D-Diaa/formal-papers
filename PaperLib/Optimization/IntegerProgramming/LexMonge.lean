/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.IntegerProgramming.ThreeDimMonge

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Lexicographic 3D Monge Sequences and Slice-Wise Separation

This module defines the canonical lexicographic enumeration of `Fin l × Fin m × Fin n`, establishes
an infinite family of 3-dimensional Monge sequences with quadratic cost arrays, and constructs a
binary `2 × 2 × 2` counterexample separating fixed-coordinate 2D slice Monge sequences from the
3-dimensional Monge property and North-West-Up optimality. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.finProdLexList`: canonical lexicographic enumeration of `Fin l × Fin m × Fin n`.

## Main results

* `Matrix.finProdLexList_def`, `Matrix.mem_finProdLexList`,
  `Matrix.nodup_finProdLexList`, `Matrix.idxOf_finProdLexList_lt_iff`:
  unfolding, completeness, duplicate-freeness, and order equivalence along `finProdLexList`.
* `Matrix.quadratic_lex_isThreeDimMongeSequence`: for all `l, m, n : ℕ`,
  `finProdLexList l m n` is a 3-dimensional Monge sequence for
  `c (i, j, k) = -(i * j + j * k + i * k)`.
* `Matrix.exists_not_isThreeDimMongeSequence_of_twoDimSliceMonge`: binary `2 × 2 × 2`
  separation witness whose 2D coordinate slices are all 2D Monge sequences, yet the 3D sequence
  fails `Matrix.IsThreeDimMongeSequence` and `Matrix.northWestUp` fails optimality on unit
  marginals.

## References

* R. Rudolf (1998), characterization of 3-dimensional Monge sequences and 3-way North-West-Up
  optimality.
* R. E. Burkard, B. Klinz, and R. Rudolf (1996), Monge properties in combinatorial optimization.

## Tags

Monge sequence, 3-way transportation, lexicographic order, North-West-Up
-/

public section

namespace Matrix

/-! ### 1. Canonical lexicographic enumeration of finite 3-way arrays -/

section LexEnumeration

/-- The canonical lexicographic enumeration of `Fin l × Fin m × Fin n`. -/
def finProdLexList (l m n : ℕ) : List (Fin l × Fin m × Fin n) :=
  (List.finRange l).flatMap fun i ↦
    (List.finRange m).flatMap fun j ↦
      (List.finRange n).map fun k ↦ (i, j, k)

/-- Definitional unfolding of `Matrix.finProdLexList`. -/
lemma finProdLexList_def (l m n : ℕ) :
    finProdLexList l m n =
      (List.finRange l).flatMap fun i ↦
        (List.finRange m).flatMap fun j ↦
          (List.finRange n).map fun k ↦ (i, j, k) := by
  rfl

/-- Every index triple in `Fin l × Fin m × Fin n` occurs in `finProdLexList l m n`. -/
@[simp]
theorem mem_finProdLexList {l m n : ℕ} (p : Fin l × Fin m × Fin n) :
    p ∈ finProdLexList l m n := by
  rw [finProdLexList_def, List.mem_flatMap]
  refine ⟨p.1, List.mem_finRange p.1, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨p.2.1, List.mem_finRange p.2.1, ?_⟩
  rw [List.mem_map]
  exact ⟨p.2.2, List.mem_finRange p.2.2, rfl⟩

/-- The lexicographic enumeration `finProdLexList l m n` is duplicate-free. -/
theorem nodup_finProdLexList (l m n : ℕ) : (finProdLexList l m n).Nodup := by
  rw [finProdLexList_def, List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun j _ ↦ (List.nodup_finRange n).map fun k₁ k₂ h ↦ congrArg (·.2.2) h, ?_⟩
    refine (List.pairwise_lt_finRange m).imp fun {j₁ j₂} hj p hp₁ hp₂ ↦ ?_
    rw [List.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨k₁, _, rfl⟩
    rcases hp₂ with ⟨k₂, _, hk⟩
    exact hj.ne (congrArg (·.2.1) hk).symm
  · refine (List.pairwise_lt_finRange l).imp fun {i₁ i₂} hi p hp₁ hp₂ ↦ ?_
    rw [List.mem_flatMap] at hp₁ hp₂
    rcases hp₁ with ⟨j₁, _, hp₁⟩
    rcases hp₂ with ⟨j₂, _, hp₂⟩
    rw [List.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨k₁, _, rfl⟩
    rcases hp₂ with ⟨k₂, _, hk⟩
    exact hi.ne (congrArg Prod.fst hk).symm

private def LexLt {l m n : ℕ} (p q : Fin l × Fin m × Fin n) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2.1 < q.2.1) ∨ (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 < q.2.2)

private lemma lexLt_irrefl {l m n : ℕ} (p : Fin l × Fin m × Fin n) : ¬ LexLt p p := by
  rintro (h | ⟨_, h⟩ | ⟨_, _, h⟩) <;> exact lt_irrefl _ h

private lemma lexLt_asymm {l m n : ℕ} {p q : Fin l × Fin m × Fin n}
    (hpq : LexLt p q) (hqp : LexLt q p) : False := by
  rcases hpq with h1 | ⟨e1, h2⟩ | ⟨e1, e2, h3⟩ <;>
    rcases hqp with h1' | ⟨e1', h2'⟩ | ⟨e1', e2', h3'⟩
  · exact lt_asymm h1 h1'
  · rw [e1'] at h1; exact lt_irrefl _ h1
  · rw [e1'] at h1; exact lt_irrefl _ h1
  · rw [e1] at h1'; exact lt_irrefl _ h1'
  · exact lt_asymm h2 h2'
  · rw [e2'] at h2; exact lt_irrefl _ h2
  · rw [e1] at h1'; exact lt_irrefl _ h1'
  · rw [e2] at h2'; exact lt_irrefl _ h2'
  · exact lt_asymm h3 h3'

private lemma pairwise_lexLt_finProdLexList (l m n : ℕ) :
    (finProdLexList l m n).Pairwise LexLt := by
  rw [finProdLexList_def, List.pairwise_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun j _ ↦ ?_, ?_⟩
    · exact List.pairwise_map.2 ((List.pairwise_lt_finRange n).imp fun h ↦
        Or.inr (Or.inr ⟨rfl, rfl, h⟩))
    · refine (List.pairwise_lt_finRange m).imp fun {j₁ j₂} hj p₁ hp₁ p₂ hp₂ ↦ ?_
      rw [List.mem_map] at hp₁ hp₂
      rcases hp₁ with ⟨k₁, _, rfl⟩
      rcases hp₂ with ⟨k₂, _, rfl⟩
      exact Or.inr (Or.inl ⟨rfl, hj⟩)
  · refine (List.pairwise_lt_finRange l).imp fun {i₁ i₂} hi p₁ hp₁ p₂ hp₂ ↦ ?_
    rw [List.mem_flatMap] at hp₁ hp₂
    rcases hp₁ with ⟨j₁, _, hp₁⟩
    rcases hp₂ with ⟨j₂, _, hp₂⟩
    rw [List.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨k₁, _, rfl⟩
    rcases hp₂ with ⟨k₂, _, rfl⟩
    exact Or.inl hi

/-- List-index order along `finProdLexList l m n` coincides with strict lexicographic order. -/
theorem idxOf_finProdLexList_lt_iff {l m n : ℕ} (p q : Fin l × Fin m × Fin n) :
    (finProdLexList l m n).idxOf p < (finProdLexList l m n).idxOf q ↔
      p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2.1 < q.2.1) ∨
        (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 < q.2.2) := by
  change (finProdLexList l m n).idxOf p < (finProdLexList l m n).idxOf q ↔ LexLt p q
  let L := finProdLexList l m n
  have hpair := List.pairwise_iff_getElem.1 (pairwise_lexLt_finProdLexList l m n)
  have hp_mem : p ∈ L := mem_finProdLexList p
  have hq_mem : q ∈ L := mem_finProdLexList q
  have hp_lt : L.idxOf p < L.length := List.idxOf_lt_length_iff.2 hp_mem
  have hq_lt : L.idxOf q < L.length := List.idxOf_lt_length_iff.2 hq_mem
  have hp_get : L[L.idxOf p] = p := List.getElem_idxOf hp_lt
  have hq_get : L[L.idxOf q] = q := List.getElem_idxOf hq_lt
  constructor
  · intro hlt
    have hres := hpair (L.idxOf p) (L.idxOf q) hp_lt hq_lt hlt
    rwa [hp_get, hq_get] at hres
  · intro hlex
    by_contra hnot
    rcases Nat.lt_trichotomy (L.idxOf p) (L.idxOf q) with hlt | heq | hgt
    · exact hnot hlt
    · have hpq : p = q := by
        rw [← hp_get, ← hq_get]
        simp only [heq]
      subst hpq
      exact lexLt_irrefl p hlex
    · have hqp_lex : LexLt q p := by
        have hres := hpair (L.idxOf q) (L.idxOf p) hq_lt hp_lt hgt
        rwa [hp_get, hq_get] at hres
      exact lexLt_asymm hlex hqp_lex

end LexEnumeration

/-! ### 2. Quadratic 3D Monge family and 2D-slice separation witness -/

section WitnessAndSeparation

private lemma fin_le_of_not_lt_false {n : ℕ} {a b : Fin n}
    (h : b < a → False) : (a : ℝ) ≤ b :=
  Nat.cast_le.2 (le_of_not_gt h)

private lemma fst_le_of_finProdLexList_idxOf {l m n : ℕ} {i₁ i₂ : Fin l} {j₁ : Fin m}
    {k₁ : Fin n}
    (hlt : i₂ ≠ i₁ →
      (finProdLexList l m n).idxOf (i₁, j₁, k₁) <
        (finProdLexList l m n).idxOf (i₂, j₁, k₁)) :
    (i₁ : ℝ) ≤ i₂ :=
  fin_le_of_not_lt_false fun hba ↦
    match (idxOf_finProdLexList_lt_iff _ _).1 (hlt hba.ne) with
    | .inl h => lt_asymm hba h
    | .inr (.inl ⟨_, h⟩) | .inr (.inr ⟨_, _, h⟩) => lt_irrefl _ h

private lemma snd₁_le_of_finProdLexList_idxOf {l m n : ℕ} {i₁ : Fin l} {j₁ j₂ : Fin m}
    {k₁ : Fin n}
    (hlt : j₂ ≠ j₁ →
      (finProdLexList l m n).idxOf (i₁, j₁, k₁) <
        (finProdLexList l m n).idxOf (i₁, j₂, k₁)) :
    (j₁ : ℝ) ≤ j₂ :=
  fin_le_of_not_lt_false fun hba ↦
    match (idxOf_finProdLexList_lt_iff _ _).1 (hlt hba.ne) with
    | .inr (.inl ⟨_, h⟩) => lt_asymm hba h
    | .inl h | .inr (.inr ⟨_, _, h⟩) => lt_irrefl _ h

private lemma snd₂_le_of_finProdLexList_idxOf {l m n : ℕ} {i₁ : Fin l} {j₁ : Fin m}
    {k₁ k₂ : Fin n}
    (hlt : k₂ ≠ k₁ →
      (finProdLexList l m n).idxOf (i₁, j₁, k₁) <
        (finProdLexList l m n).idxOf (i₁, j₁, k₂)) :
    (k₁ : ℝ) ≤ k₂ :=
  fin_le_of_not_lt_false fun hba ↦
    match (idxOf_finProdLexList_lt_iff _ _).1 (hlt hba.ne) with
    | .inr (.inr ⟨_, _, h⟩) => lt_asymm hba h
    | .inl h | .inr (.inl ⟨_, h⟩) => lt_irrefl _ h

/-- **Quadratic lexicographic 3D Monge family.** For all `l, m, n : ℕ`, the lexicographic
enumeration `finProdLexList l m n` is a 3-dimensional Monge sequence for the quadratic cost
`c (i, j, k) = -(i * j + j * k + i * k)`. -/
theorem quadratic_lex_isThreeDimMongeSequence (l m n : ℕ) :
    IsThreeDimMongeSequence (finProdLexList l m n)
      (fun p : Fin l × Fin m × Fin n ↦
        -((p.1 : ℝ) * p.2.1 + p.2.1 * p.2.2 + p.1 * p.2.2)) := by
  rw [isThreeDimMongeSequence_iff]
  constructor
  · -- Step 1: 2-term corner-swap inequalities on `2 × 2 × 2` boxes.
    intro i₁ i₂ j₁ j₂ k₁ k₂ hprec
    have hi : (i₁ : ℝ) ≤ i₂ := fst_le_of_finProdLexList_idxOf fun hne ↦
      hprec (i₂, j₁, k₁) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
        (fun heq ↦ hne (congrArg Prod.fst heq))
    have hj : (j₁ : ℝ) ≤ j₂ := snd₁_le_of_finProdLexList_idxOf fun hne ↦
      hprec (i₁, j₂, k₁) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
        (fun heq ↦ hne (congrArg (·.2.1) heq))
    have hk : (k₁ : ℝ) ≤ k₂ := snd₂_le_of_finProdLexList_idxOf fun hne ↦
      hprec (i₁, j₁, k₂) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
        (fun heq ↦ hne (congrArg (·.2.2) heq))
    have h1 : 0 ≤ ((i₂ : ℝ) - i₁ + (j₂ - j₁)) * (k₂ - k₁) :=
      mul_nonneg (add_nonneg (sub_nonneg.2 hi) (sub_nonneg.2 hj)) (sub_nonneg.2 hk)
    have h2 : 0 ≤ ((i₂ : ℝ) - i₁ + (k₂ - k₁)) * (j₂ - j₁) :=
      mul_nonneg (add_nonneg (sub_nonneg.2 hi) (sub_nonneg.2 hk)) (sub_nonneg.2 hj)
    have h3 : 0 ≤ ((j₂ : ℝ) - j₁ + (k₂ - k₁)) * (i₂ - i₁) :=
      mul_nonneg (add_nonneg (sub_nonneg.2 hj) (sub_nonneg.2 hk)) (sub_nonneg.2 hi)
    refine ⟨by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith⟩
  · -- Step 2: 3-term 6-entry swap disjunction on `3 × 3 × 3` boxes.
    intro i₁ i₂ i₃ j₁ j₂ j₃ k₁ k₂ k₃ _ _ _ _ _ _ hprec
    have hi2 : (i₁ : ℝ) ≤ i₂ := fst_le_of_finProdLexList_idxOf fun hne ↦
      hprec (i₂, j₁, k₁) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inl rfl)
        (fun heq ↦ hne (congrArg Prod.fst heq))
    have hi3 : (i₁ : ℝ) ≤ i₃ := fst_le_of_finProdLexList_idxOf fun hne ↦
      hprec (i₃, j₁, k₁) (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inl rfl)
        (fun heq ↦ hne (congrArg Prod.fst heq))
    have hj2 : (j₁ : ℝ) ≤ j₂ := snd₁_le_of_finProdLexList_idxOf fun hne ↦
      hprec (i₁, j₂, k₁) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl)
        (fun heq ↦ hne (congrArg (·.2.1) heq))
    have hj3 : (j₁ : ℝ) ≤ j₃ := snd₁_le_of_finProdLexList_idxOf fun hne ↦
      hprec (i₁, j₃, k₁) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inl rfl)
        (fun heq ↦ hne (congrArg (·.2.1) heq))
    have hk2 : (k₁ : ℝ) ≤ k₂ := snd₂_le_of_finProdLexList_idxOf fun hne ↦
      hprec (i₁, j₁, k₂) (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl))
        (fun heq ↦ hne (congrArg (·.2.2) heq))
    have hk3 : (k₁ : ℝ) ≤ k₃ := snd₂_le_of_finProdLexList_idxOf fun hne ↦
      hprec (i₁, j₁, k₃) (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inr rfl))
        (fun heq ↦ hne (congrArg (·.2.2) heq))
    have hij2 : 0 ≤ ((i₂ : ℝ) - i₁) * (j₂ - j₁) :=
      mul_nonneg (sub_nonneg.2 hi2) (sub_nonneg.2 hj2)
    rcases le_total (k₃ : ℝ) (k₂ : ℝ) with hk32 | hk23
    · have p1 : 0 ≤ ((j₃ : ℝ) - j₁) * (k₃ - k₁) :=
        mul_nonneg (sub_nonneg.2 hj3) (sub_nonneg.2 hk3)
      have p2 : 0 ≤ ((i₃ : ℝ) - i₁) * (k₃ - k₁) :=
        mul_nonneg (sub_nonneg.2 hi3) (sub_nonneg.2 hk3)
      have p3 : 0 ≤ ((i₂ : ℝ) - i₁) * (k₂ - k₃) :=
        mul_nonneg (sub_nonneg.2 hi2) (sub_nonneg.2 hk32)
      exact Or.inl (by dsimp only; linarith)
    · have p1 : 0 ≤ ((j₃ : ℝ) - j₁) * (k₂ - k₁) :=
        mul_nonneg (sub_nonneg.2 hj3) (sub_nonneg.2 hk2)
      have p2 : 0 ≤ ((j₂ : ℝ) - j₁) * (k₃ - k₂) :=
        mul_nonneg (sub_nonneg.2 hj2) (sub_nonneg.2 hk23)
      have p3 : 0 ≤ ((i₃ : ℝ) - i₁) * (k₂ - k₁) :=
        mul_nonneg (sub_nonneg.2 hi3) (sub_nonneg.2 hk2)
      exact Or.inr (Or.inl (by dsimp only; linarith))

/-- **2D-slice versus 3D Monge separation witness.** On `Fin 2 × Fin 2 × Fin 2`, there exists a
complete duplicate-free enumeration `S` and a binary cost array `c : Fin 2 × Fin 2 × Fin 2 → ℝ`
(`c p ∈ {0, 1}`) such that every fixed-coordinate 2D slice of `S` satisfies the 2-dimensional Monge
property for the restricted cost, yet `S` fails `IsThreeDimMongeSequence S c` and
`northWestUp S` fails to minimize `∑ p, c p * x p` on unit marginals. -/
theorem exists_not_isThreeDimMongeSequence_of_twoDimSliceMonge :
    ∃ (S : List (Fin 2 × Fin 2 × Fin 2)) (c : Fin 2 × Fin 2 × Fin 2 → ℝ),
      S.Nodup ∧
      (∀ p, p ∈ S) ∧
      (∀ p, c p = 0 ∨ c p = 1) ∧
      (∀ i : Fin 2, ∀ a₁ a₂ b₁ b₂ : Fin 2,
        (∀ q : Fin 2 × Fin 2, (q.1 = a₁ ∨ q.1 = a₂) → (q.2 = b₁ ∨ q.2 = b₂) →
          q ≠ (a₁, b₁) →
          (S.filterMap fun p ↦ if p.1 = i then some (p.2.1, p.2.2) else none).idxOf (a₁, b₁) <
            (S.filterMap fun p ↦ if p.1 = i then some (p.2.1, p.2.2) else none).idxOf q) →
        c (i, a₁, b₁) + c (i, a₂, b₂) ≤ c (i, a₁, b₂) + c (i, a₂, b₁)) ∧
      (∀ j : Fin 2, ∀ a₁ a₂ b₁ b₂ : Fin 2,
        (∀ q : Fin 2 × Fin 2, (q.1 = a₁ ∨ q.1 = a₂) → (q.2 = b₁ ∨ q.2 = b₂) →
          q ≠ (a₁, b₁) →
          (S.filterMap fun p ↦ if p.2.1 = j then some (p.1, p.2.2) else none).idxOf (a₁, b₁) <
            (S.filterMap fun p ↦ if p.2.1 = j then some (p.1, p.2.2) else none).idxOf q) →
        c (a₁, j, b₁) + c (a₂, j, b₂) ≤ c (a₁, j, b₂) + c (a₂, j, b₁)) ∧
      (∀ k : Fin 2, ∀ a₁ a₂ b₁ b₂ : Fin 2,
        (∀ q : Fin 2 × Fin 2, (q.1 = a₁ ∨ q.1 = a₂) → (q.2 = b₁ ∨ q.2 = b₂) →
          q ≠ (a₁, b₁) →
          (S.filterMap fun p ↦ if p.2.2 = k then some (p.1, p.2.1) else none).idxOf (a₁, b₁) <
            (S.filterMap fun p ↦ if p.2.2 = k then some (p.1, p.2.1) else none).idxOf q) →
        c (a₁, b₁, k) + c (a₂, b₂, k) ≤ c (a₁, b₂, k) + c (a₂, b₁, k)) ∧
      ¬ IsThreeDimMongeSequence S c ∧
      ¬ IsMinOn (fun x : Fin 2 × Fin 2 × Fin 2 → ℝ ↦ ∑ p, c p * x p)
          (threeWayTransportationPolytope
            (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)))
          (northWestUp S (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ))
            (fun _ : Fin 2 ↦ (1 : ℝ))) := by
  let S : List (Fin 2 × Fin 2 × Fin 2) :=
    [(0, 0, 0), (1, 0, 1), (1, 1, 0), (0, 1, 1),
     (1, 1, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
  let c : Fin 2 × Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (1, 1, 1) then 1 else 0
  have hnodup : S.Nodup := by decide
  have hmem : ∀ p : Fin 2 × Fin 2 × Fin 2, p ∈ S := by decide
  have hc01 : ∀ p, c p = 0 ∨ c p = 1 := fun p ↦ by
    dsimp [c]; split_ifs <;> simp
  have h2d : ∀ (s : List (Fin 2 × Fin 2)),
      (s = [(0, 1), (1, 0), (1, 1), (0, 0)] ∨ s = [(1, 0), (0, 1), (1, 1), (0, 0)]) →
      ∀ a₁ a₂ b₁ b₂ : Fin 2,
        (∀ q : Fin 2 × Fin 2, (q.1 = a₁ ∨ q.1 = a₂) → (q.2 = b₁ ∨ q.2 = b₂) →
          q ≠ (a₁, b₁) → s.idxOf (a₁, b₁) < s.idxOf q) →
        (if (a₁, b₁) = (1, 1) then (1 : ℝ) else 0) +
            (if (a₂, b₂) = (1, 1) then 1 else 0) ≤
          (if (a₁, b₂) = (1, 1) then 1 else 0) +
            (if (a₂, b₁) = (1, 1) then 1 else 0) := by
    intro s hs a₁ a₂ b₁ b₂ hprec
    rcases hs with rfl | rfl <;>
      fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      dsimp at *
    all_goals first
      | (norm_num; done)
      | exact absurd (hprec (0, 1) (by decide) (by decide) (by decide)) (by simp)
  have hs0 : ∀ i : Fin 2, ∀ a₁ a₂ b₁ b₂ : Fin 2,
      (∀ q : Fin 2 × Fin 2, (q.1 = a₁ ∨ q.1 = a₂) → (q.2 = b₁ ∨ q.2 = b₂) →
        q ≠ (a₁, b₁) →
        (S.filterMap fun p ↦ if p.1 = i then some (p.2.1, p.2.2) else none).idxOf (a₁, b₁) <
          (S.filterMap fun p ↦ if p.1 = i then some (p.2.1, p.2.2) else none).idxOf q) →
      c (i, a₁, b₁) + c (i, a₂, b₂) ≤ c (i, a₁, b₂) + c (i, a₂, b₁) := by
    intro i a₁ a₂ b₁ b₂ hprec
    fin_cases i
    · dsimp [c]; simp
    · dsimp [c]
      simpa using h2d _ (Or.inl (by decide)) a₁ a₂ b₁ b₂ hprec
  have hs1 : ∀ j : Fin 2, ∀ a₁ a₂ b₁ b₂ : Fin 2,
      (∀ q : Fin 2 × Fin 2, (q.1 = a₁ ∨ q.1 = a₂) → (q.2 = b₁ ∨ q.2 = b₂) →
        q ≠ (a₁, b₁) →
        (S.filterMap fun p ↦ if p.2.1 = j then some (p.1, p.2.2) else none).idxOf (a₁, b₁) <
          (S.filterMap fun p ↦ if p.2.1 = j then some (p.1, p.2.2) else none).idxOf q) →
      c (a₁, j, b₁) + c (a₂, j, b₂) ≤ c (a₁, j, b₂) + c (a₂, j, b₁) := by
    intro j a₁ a₂ b₁ b₂ hprec
    fin_cases j
    · dsimp [c]; simp
    · dsimp [c]
      simpa using h2d _ (Or.inr (by decide)) a₁ a₂ b₁ b₂ hprec
  have hs2 : ∀ k : Fin 2, ∀ a₁ a₂ b₁ b₂ : Fin 2,
      (∀ q : Fin 2 × Fin 2, (q.1 = a₁ ∨ q.1 = a₂) → (q.2 = b₁ ∨ q.2 = b₂) →
        q ≠ (a₁, b₁) →
        (S.filterMap fun p ↦ if p.2.2 = k then some (p.1, p.2.1) else none).idxOf (a₁, b₁) <
          (S.filterMap fun p ↦ if p.2.2 = k then some (p.1, p.2.1) else none).idxOf q) →
      c (a₁, b₁, k) + c (a₂, b₂, k) ≤ c (a₁, b₂, k) + c (a₂, b₁, k) := by
    intro k a₁ a₂ b₁ b₂ hprec
    fin_cases k
    · dsimp [c]; simp
    · dsimp [c]
      simpa using h2d _ (Or.inr (by decide)) a₁ a₂ b₁ b₂ hprec
  have hnotM : ¬ IsThreeDimMongeSequence S c := by
    intro hM
    have h2 := (isThreeDimMongeSequence_iff.1 hM).1 0 1 0 1 0 1 fun q _ _ _ hq ↦ by
      rcases q with ⟨a, b, d⟩
      fin_cases a <;> fin_cases b <;> fin_cases d
      · exact absurd rfl hq
      all_goals decide
    have hval : c (0, 0, 0) + c (1, 1, 1) ≤ c (0, 0, 1) + c (1, 1, 0) := h2.1
    dsimp [c] at hval
    norm_num at hval
  have hnotMin :
      ¬ IsMinOn (fun x : Fin 2 × Fin 2 × Fin 2 → ℝ ↦ ∑ p, c p * x p)
          (threeWayTransportationPolytope
            (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)))
          (northWestUp S (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ))
            (fun _ : Fin 2 ↦ (1 : ℝ))) := by
    intro hmin
    let y : Fin 2 × Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (1, 0, 0) ∨ p = (0, 1, 1) then 1 else 0
    have hy_mem : y ∈ threeWayTransportationPolytope
        (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) := by
      refine ⟨fun p ↦ by dsimp [y]; split_ifs <;> norm_num, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp only [Fin.sum_univ_two] <;> simp [y]
      · intro j; fin_cases j <;> simp only [Fin.sum_univ_two] <;> simp [y]
      · intro k; fin_cases k <;> simp only [Fin.sum_univ_two] <;> simp [y]
    have hle := hmin hy_mem
    dsimp [Set.mem_ofPred_eq] at hle
    have h1 : (fun _ : Fin 2 ↦ ((1 : ℤ) : ℝ)) = fun _ ↦ (1 : ℝ) := funext fun _ ↦ Int.cast_one
    have hcast := northWestUp_map_intCast S (fun _ : Fin 2 ↦ (1 : ℤ)) (fun _ ↦ 1) (fun _ ↦ 1)
    have hnw_111 :
        northWestUp S (fun _ : Fin 2 ↦ (1 : ℤ)) (fun _ ↦ 1) (fun _ ↦ 1) (1, 1, 1) = 1 := by
      decide
    have hcost_nw :
        ∑ p, c p * northWestUp S (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) p = 1 := by
      rw [Finset.sum_eq_single (1, 1, 1)]
      · rw [← h1, hcast]; dsimp only; rw [hnw_111]; dsimp [c]; norm_num
      · intro p _ hp; dsimp [c]; rw [ite_eq_right hp, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcost_y : ∑ p, c p * y p = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rcases p with ⟨a, b, d⟩
      fin_cases a <;> fin_cases b <;> fin_cases d <;> simp [c, y]
    linarith
  exact ⟨S, c, hnodup, hmem, hc01, hs0, hs1, hs2, hnotM, hnotMin⟩

end WitnessAndSeparation

end Matrix
