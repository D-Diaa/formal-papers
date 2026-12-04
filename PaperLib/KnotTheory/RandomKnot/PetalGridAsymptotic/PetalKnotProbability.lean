/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even-Zohar–Hass–Linial–Nowik Petal Permutation Knots and Random Knotting Decay

Adams petal permutation knot diagrams, the exact Polyak–Viro / Even-Zohar–Hass–Linial–Nowik
second Vassiliev invariant `c₂`, trivial-pair stabilization invariance, exact `S₃`/`S₅`
classifications, closed-form uniform expectation `n (n - 1) / 24` and variance laws (including
additive band-sum petal chains), and the Frisch–Wasserman–Delbrück / Sumners–Whittington Kesten
pattern exponential decay of unknotting probabilities (`randomKnotting_expDecay_unknotProb`).

All proofs rely solely on standard Lean axioms.
-/

namespace PaperLib.KnotTheory.RandomKnot

public section

/-! ### Section 1: Petal Permutation Knot Model and Vassiliev Invariant `c₂` -/

/-- A petal projection knot diagram with `2 * n + 1` strands, encoded by a permutation of
`Fin (2 * n + 1)` giving the vertical height ordering of the strands through the petal axis. -/
@[ext]
structure PetalPermutationKnot (n : ℕ) where
  /-- The vertical height permutation of the `2 * n + 1` petal strands. -/
  perm : Equiv.Perm (Fin (2 * n + 1))
deriving DecidableEq

/-- Canonical equivalence between petal permutation knots of order `n` and `Equiv.Perm`. -/
def petalPermutationEquiv (n : ℕ) :
    PetalPermutationKnot n ≃ Equiv.Perm (Fin (2 * n + 1)) where
  toFun K := K.perm
  invFun σ := ⟨σ⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem petalPermutationEquiv_apply {n : ℕ} (K : PetalPermutationKnot n) :
    petalPermutationEquiv n K = K.perm := by rfl

@[simp] theorem petalPermutationEquiv_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin (2 * n + 1))) :
    (petalPermutationEquiv n).symm σ = ⟨σ⟩ := by rfl

/-- Finite type instance on `PetalPermutationKnot n`. -/
instance instFintypePetalPermutationKnot (n : ℕ) : Fintype (PetalPermutationKnot n) :=
  Fintype.ofEquiv (Equiv.Perm (Fin (2 * n + 1))) (petalPermutationEquiv n).symm

/-- There are `(2 * n + 1)!` petal permutation knots of order `n`. -/
theorem petalPermutationKnot_card (n : ℕ) :
    Fintype.card (PetalPermutationKnot n) = (2 * n + 1).factorial := by
  rw [Fintype.card_congr (petalPermutationEquiv n), Fintype.card_perm, Fintype.card_fin]

/-- Signed crossing orientation between strands `i` and `j` of a petal permutation knot:
for `i < j`, `(-1)^(i + j)` if strand `i` passes over strand `j` (`K.perm i > K.perm j`),
and `-(-1)^(i + j)` otherwise; `0` when `j ≤ i`. -/
def petalCrossingSign {n : ℕ} (K : PetalPermutationKnot n) (i j : Fin (2 * n + 1)) : ℤ :=
  if i < j then
    if K.perm j < K.perm i then (-1 : ℤ) ^ (i.1 + j.1) else -((-1 : ℤ) ^ (i.1 + j.1))
  else 0

theorem petalCrossingSign_def {n : ℕ} (K : PetalPermutationKnot n) (i j : Fin (2 * n + 1)) :
    petalCrossingSign K i j =
      if i < j then
        if K.perm j < K.perm i then (-1 : ℤ) ^ (i.1 + j.1) else -((-1 : ℤ) ^ (i.1 + j.1))
      else 0 := by rfl

@[simp] theorem petalCrossingSign_self {n : ℕ} (K : PetalPermutationKnot n) (i : Fin (2 * n + 1)) :
    petalCrossingSign K i i = 0 := by simp [petalCrossingSign]

/-- Four-strand arrow-diagram contribution to the second Vassiliev invariant `c₂`. -/
def petalVassilievC2Four {n : ℕ} (K : PetalPermutationKnot n) : ℤ :=
  ∑ i : Fin (2 * n + 1), ∑ j ∈ Finset.Ioi i, ∑ k ∈ Finset.Ioi j, ∑ l ∈ Finset.Ioi k,
    if K.perm k < K.perm i ∧ K.perm j < K.perm l then
      -((-1 : ℤ) ^ (i.1 + j.1 + k.1 + l.1))
    else 0

/-- First three-strand contribution to `c₂` (even first index). -/
def petalVassilievC2ThreeA {n : ℕ} (K : PetalPermutationKnot n) : ℤ :=
  ∑ a : Fin (2 * n + 1), ∑ b ∈ Finset.Ioi a, ∑ c ∈ Finset.Ioi b,
    if Even a.1 ∧ K.perm b < K.perm a ∧ K.perm a < K.perm c then
      -((-1 : ℤ) ^ (b.1 + c.1))
    else 0

/-- Second three-strand contribution to `c₂` (odd middle index). -/
def petalVassilievC2ThreeB {n : ℕ} (K : PetalPermutationKnot n) : ℤ :=
  ∑ a : Fin (2 * n + 1), ∑ b ∈ Finset.Ioi a, ∑ c ∈ Finset.Ioi b,
    if Odd b.1 ∧ K.perm b < K.perm a ∧ K.perm b < K.perm c then
      -((-1 : ℤ) ^ (a.1 + c.1))
    else 0

/-- Third three-strand contribution to `c₂` (even last index). -/
def petalVassilievC2ThreeC {n : ℕ} (K : PetalPermutationKnot n) : ℤ :=
  ∑ a : Fin (2 * n + 1), ∑ b ∈ Finset.Ioi a, ∑ c ∈ Finset.Ioi b,
    if Even c.1 ∧ K.perm b < K.perm c ∧ K.perm c < K.perm a then
      -((-1 : ℤ) ^ (a.1 + b.1))
    else 0

/-- The exact Polyak–Viro / Even-Zohar–Hass–Linial–Nowik second Vassiliev invariant `c₂`
for a petal permutation knot `K`. -/
def petalVassilievC2 {n : ℕ} (K : PetalPermutationKnot n) : ℤ :=
  petalVassilievC2Four K + petalVassilievC2ThreeA K +
    petalVassilievC2ThreeB K + petalVassilievC2ThreeC K

theorem petalVassilievC2_def {n : ℕ} (K : PetalPermutationKnot n) :
    petalVassilievC2 K =
      petalVassilievC2Four K + petalVassilievC2ThreeA K +
        petalVassilievC2ThreeB K + petalVassilievC2ThreeC K := by rfl

private def embedFinTwo (n : ℕ) (x : Fin (2 * n + 1)) : Fin (2 * (n + 1) + 1) := ⟨x.1, by omega⟩
private def topOddFin (n : ℕ) : Fin (2 * (n + 1) + 1) := ⟨2 * n + 1, by omega⟩
private def topEvenFin (n : ℕ) : Fin (2 * (n + 1) + 1) := ⟨2 * n + 2, by omega⟩

private theorem embedFinTwo_val (n : ℕ) (x : Fin (2 * n + 1)) : (embedFinTwo n x).1 = x.1 := rfl
private theorem topOddFin_val (n : ℕ) : (topOddFin n).1 = 2 * n + 1 := rfl
private theorem topEvenFin_val (n : ℕ) : (topEvenFin n).1 = 2 * n + 2 := rfl
private theorem embedFinTwo_injective (n : ℕ) : Function.Injective (embedFinTwo n) :=
  fun _ _ h => Fin.ext (congrArg (fun z : Fin (2 * (n + 1) + 1) => z.1) h)
private theorem embedFinTwo_lt_iff {n : ℕ} {a b : Fin (2 * n + 1)} :
    embedFinTwo n a < embedFinTwo n b ↔ a < b := Iff.rfl
private theorem embedFinTwo_lt_topOdd (n : ℕ) (x : Fin (2 * n + 1)) :
    embedFinTwo n x < topOddFin n := x.isLt
private theorem embedFinTwo_lt_topEven (n : ℕ) (x : Fin (2 * n + 1)) :
    embedFinTwo n x < topEvenFin n := by change x.1 < 2 * n + 2; omega
private theorem not_topOdd_lt_embedFinTwo (n : ℕ) (x : Fin (2 * n + 1)) :
    ¬ (topOddFin n < embedFinTwo n x) := by change ¬ (2 * n + 1 < x.1); omega
private theorem not_topEven_lt_embedFinTwo (n : ℕ) (x : Fin (2 * n + 1)) :
    ¬ (topEvenFin n < embedFinTwo n x) := by change ¬ (2 * n + 2 < x.1); omega

private def extendPermTwo {n : ℕ} (σ : Equiv.Perm (Fin (2 * n + 1))) :
    Equiv.Perm (Fin (2 * (n + 1) + 1)) where
  toFun x := if h : x.1 < 2 * n + 1 then embedFinTwo n (σ ⟨x.1, h⟩) else x
  invFun x := if h : x.1 < 2 * n + 1 then embedFinTwo n (σ.symm ⟨x.1, h⟩) else x
  left_inv x := by
    dsimp only; split_ifs with h h2
    · apply Fin.ext; change (σ.symm (σ ⟨x.1, h⟩)).1 = x.1; simp
    · exact absurd (σ ⟨x.1, h⟩).isLt h2
    · rfl
  right_inv x := by
    dsimp only; split_ifs with h h2
    · apply Fin.ext; change (σ (σ.symm ⟨x.1, h⟩)).1 = x.1; simp
    · exact absurd (σ.symm ⟨x.1, h⟩).isLt h2
    · rfl

/-- Trivial-pair stabilization of a petal permutation knot: appends two adjacent strands
at the top two heights `(2 * n + 1, 2 * n + 2)` fixed by the permutation. -/
def stabilizePetal {n : ℕ} (K : PetalPermutationKnot n) : PetalPermutationKnot (n + 1) :=
  ⟨extendPermTwo K.perm⟩

/-- Iterated trivial-pair stabilization by `k` pairs of top strands. -/
def stabilizePetalIter {n : ℕ} (K : PetalPermutationKnot n) :
    (k : ℕ) → PetalPermutationKnot (n + k)
  | 0 => K
  | k + 1 => stabilizePetal (stabilizePetalIter K k)

@[simp]
theorem stabilizePetalIter_zero {n : ℕ} (K : PetalPermutationKnot n) :
    stabilizePetalIter K 0 = K := by rfl

@[simp]
theorem stabilizePetalIter_succ {n : ℕ} (K : PetalPermutationKnot n) (k : ℕ) :
    stabilizePetalIter K (k + 1) = stabilizePetal (stabilizePetalIter K k) := by rfl

theorem stabilizePetal_perm_val {n : ℕ} (K : PetalPermutationKnot n) (i : Fin (2 * n + 1)) :
    ((stabilizePetal K).perm ⟨i.1, by omega⟩).1 = (K.perm i).1 := by
  change (if h : i.1 < 2 * n + 1 then embedFinTwo n (K.perm ⟨i.1, h⟩) else _).1 = (K.perm i).1
  simp only [i.isLt, ↓reduceDIte]; rfl

theorem stabilizePetal_injective (n : ℕ) :
    Function.Injective (stabilizePetal (n := n)) := by
  intro K₁ K₂ h
  ext i
  have h1 := stabilizePetal_perm_val K₁ i
  have h2 := stabilizePetal_perm_val K₂ i
  rw [h] at h1
  exact h1.symm.trans h2

private theorem extendPermTwo_embed {n : ℕ} (σ : Equiv.Perm (Fin (2 * n + 1)))
    (x : Fin (2 * n + 1)) : extendPermTwo σ (embedFinTwo n x) = embedFinTwo n (σ x) := by
  change (if h : x.1 < 2 * n + 1 then embedFinTwo n (σ ⟨x.1, h⟩) else embedFinTwo n x) = _
  simp only [x.isLt, ↓reduceDIte]

private theorem extendPermTwo_topOdd {n : ℕ} (σ : Equiv.Perm (Fin (2 * n + 1))) :
    extendPermTwo σ (topOddFin n) = topOddFin n := by
  change (if h : 2 * n + 1 < 2 * n + 1 then _ else topOddFin n) = _
  simp only [lt_irrefl, ↓reduceDIte]

private theorem extendPermTwo_topEven {n : ℕ} (σ : Equiv.Perm (Fin (2 * n + 1))) :
    extendPermTwo σ (topEvenFin n) = topEvenFin n := by
  change (if h : 2 * n + 2 < 2 * n + 1 then _ else topEvenFin n) = _
  simp only [show ¬ (2 * n + 2 < 2 * n + 1) by omega, ↓reduceDIte]

private theorem sum_insert_topTwo {β : Type*} [AddCommMonoid β] (n : ℕ)
    (s : Finset (Fin (2 * n + 1))) (t : Finset (Fin (2 * (n + 1) + 1)))
    (f : Fin (2 * (n + 1) + 1) → β)
    (ht : ∀ y, y ∈ t ↔ y = topEvenFin n ∨ y = topOddFin n ∨ ∃ a ∈ s, embedFinTwo n a = y) :
    ∑ y ∈ t, f y = (∑ a ∈ s, f (embedFinTwo n a)) + f (topOddFin n) + f (topEvenFin n) := by
  let S := s.map (⟨embedFinTwo n, embedFinTwo_injective n⟩ : Fin _ ↪ Fin _)
  have h1 : topOddFin n ∉ S := by
    simp only [S, Finset.mem_map, not_exists, not_and]
    intro a _ ha; have := congrArg Fin.val ha; change a.1 = 2 * n + 1 at this; omega
  have h2 : topEvenFin n ∉ insert (topOddFin n) S := by
    simp only [Finset.mem_insert, not_or, S, Finset.mem_map, not_exists, not_and]
    exact ⟨fun h => by have := congrArg Fin.val h; change 2 * n + 2 = 2 * n + 1 at this; omega,
      fun a _ ha => by have := congrArg Fin.val ha; change a.1 = 2 * n + 2 at this; omega⟩
  rw [show t = insert (topEvenFin n) (insert (topOddFin n) S) by
    ext y; simp only [ht y, Finset.mem_insert, S, Finset.mem_map]; rfl,
    Finset.sum_insert h2, Finset.sum_insert h1, Finset.sum_map]
  change f (topEvenFin n) + (f (topOddFin n) + ∑ a ∈ s, f (embedFinTwo n a)) = _; abel

private theorem sum_fin_succTwo {β : Type*} [AddCommMonoid β] (n : ℕ)
    (f : Fin (2 * (n + 1) + 1) → β) :
    ∑ x : Fin (2 * (n + 1) + 1), f x =
      (∑ x : Fin (2 * n + 1), f (embedFinTwo n x)) + f (topOddFin n) + f (topEvenFin n) :=
  sum_insert_topTwo n Finset.univ Finset.univ f fun x => by
    simp only [Finset.mem_univ, true_and, true_iff]
    by_cases hlt : x.1 < 2 * n + 1
    · exact Or.inr (Or.inr ⟨⟨x.1, hlt⟩, Fin.ext rfl⟩)
    · by_cases heq : x.1 = 2 * n + 1
      · exact Or.inr (Or.inl (Fin.ext heq))
      · exact Or.inl (Fin.ext (by change x.1 = 2 * n + 2; omega))

private theorem sum_Ioi_embedFinTwo {β : Type*} [AddCommMonoid β] (n : ℕ)
    (x : Fin (2 * n + 1)) (f : Fin (2 * (n + 1) + 1) → β) :
    ∑ y ∈ Finset.Ioi (embedFinTwo n x), f y =
      (∑ y ∈ Finset.Ioi x, f (embedFinTwo n y)) + f (topOddFin n) + f (topEvenFin n) :=
  sum_insert_topTwo n (Finset.Ioi x) (Finset.Ioi (embedFinTwo n x)) f fun y => by
    simp only [Finset.mem_Ioi]; refine ⟨fun hxy => ?_, ?_⟩
    · change x.1 < y.1 at hxy
      by_cases hlt : y.1 < 2 * n + 1
      · exact Or.inr (Or.inr ⟨⟨y.1, hlt⟩, hxy, Fin.ext rfl⟩)
      · by_cases heq : y.1 = 2 * n + 1
        · exact Or.inr (Or.inl (Fin.ext heq))
        · exact Or.inl (Fin.ext (by change y.1 = 2 * n + 2; omega))
    · rintro (rfl | rfl | ⟨_, hxa, rfl⟩)
      · exact embedFinTwo_lt_topEven n x
      · exact embedFinTwo_lt_topOdd n x
      · exact hxa

private theorem Ioi_topOddFin (n : ℕ) : Finset.Ioi (topOddFin n) = {topEvenFin n} := by
  ext y; simp only [Finset.mem_Ioi, Finset.mem_singleton]
  exact ⟨fun h => Fin.ext (by change 2 * n + 1 < y.1 at h; change y.1 = 2 * n + 2; omega),
    fun h => by subst h; change 2 * n + 1 < 2 * n + 2; omega⟩
private theorem Ioi_topEvenFin (n : ℕ) : Finset.Ioi (topEvenFin n) = ∅ := by
  ext y; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false]; change ¬ (2 * n +
    2 < y.1); omega
private theorem sum_Ioi_topEven_zero {β : Type*} [AddCommMonoid β] (n : ℕ)
    (f : Fin (2 * (n + 1) + 1) → β) : ∑ y ∈ Finset.Ioi (topEvenFin n), f y = 0 := by
  rw [Ioi_topEvenFin, Finset.sum_empty]
private theorem sum_Ioi_topOdd_Ioi_zero {β : Type*} [AddCommMonoid β] (n : ℕ)
    (f : Fin (2 * (n + 1) + 1) → Fin (2 * (n + 1) + 1) → β) :
    ∑ y ∈ Finset.Ioi (topOddFin n), ∑ z ∈ Finset.Ioi y, f y z = 0 := by
  rw [Ioi_topOddFin, Finset.sum_singleton, Ioi_topEvenFin, Finset.sum_empty]
private theorem ite_pair_cancel (n : ℕ) (P : Prop) [Decidable P] (m : ℕ) :
    (if P then -((-1 : ℤ) ^ (m + (topOddFin n).1)) else 0) +
    (if P then -((-1 : ℤ) ^ (m + (topEvenFin n).1)) else 0) = 0 := by
  split_ifs
  · rw [show m + (topEvenFin n).1 = (m + (topOddFin n).1) + 1 by
      simp only [topOddFin_val, topEvenFin_val]; omega, pow_succ]; ring
  · ring

private theorem petalVassilievC2Four_stabilize {n : ℕ} (K : PetalPermutationKnot n) :
    petalVassilievC2Four (stabilizePetal K) = petalVassilievC2Four K := by
  unfold petalVassilievC2Four stabilizePetal
  rw [sum_fin_succTwo, sum_Ioi_topOdd_Ioi_zero, sum_Ioi_topEven_zero, add_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_Ioi_embedFinTwo, sum_Ioi_topOdd_Ioi_zero, sum_Ioi_topEven_zero, add_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_Ioi_embedFinTwo, sum_Ioi_topEven_zero, add_zero, Ioi_topOddFin, Finset.sum_singleton,
    extendPermTwo_topOdd, extendPermTwo_embed]
  simp only [not_topOdd_lt_embedFinTwo, false_and, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_Ioi_embedFinTwo, add_assoc]
  simp only [extendPermTwo_embed, extendPermTwo_topOdd, extendPermTwo_topEven,
    embedFinTwo_lt_topOdd, embedFinTwo_lt_topEven, and_true, ite_pair_cancel, add_zero]
  exact Finset.sum_congr rfl fun _ _ => by simp only [embedFinTwo_lt_iff, embedFinTwo_val]

private theorem petalVassilievC2ThreeA_stabilize {n : ℕ} (K : PetalPermutationKnot n) :
    petalVassilievC2ThreeA (stabilizePetal K) = petalVassilievC2ThreeA K := by
  unfold petalVassilievC2ThreeA stabilizePetal
  rw [sum_fin_succTwo, sum_Ioi_topOdd_Ioi_zero, sum_Ioi_topEven_zero, add_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_Ioi_embedFinTwo, sum_Ioi_topEven_zero, add_zero, Ioi_topOddFin, Finset.sum_singleton,
    extendPermTwo_topOdd, extendPermTwo_embed]
  simp only [not_topOdd_lt_embedFinTwo, false_and, and_false, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_Ioi_embedFinTwo, add_assoc]
  simp only [extendPermTwo_embed, extendPermTwo_topOdd, extendPermTwo_topEven,
    embedFinTwo_lt_topOdd, embedFinTwo_lt_topEven, and_true, ite_pair_cancel, add_zero]
  exact Finset.sum_congr rfl fun _ _ => by simp only [embedFinTwo_lt_iff, embedFinTwo_val]

private theorem petalVassilievC2ThreeB_stabilize {n : ℕ} (K : PetalPermutationKnot n) :
    petalVassilievC2ThreeB (stabilizePetal K) = petalVassilievC2ThreeB K := by
  unfold petalVassilievC2ThreeB stabilizePetal
  rw [sum_fin_succTwo, sum_Ioi_topOdd_Ioi_zero, sum_Ioi_topEven_zero, add_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_Ioi_embedFinTwo, sum_Ioi_topEven_zero, add_zero, Ioi_topOddFin, Finset.sum_singleton,
    extendPermTwo_topOdd, extendPermTwo_embed]
  simp only [not_topOdd_lt_embedFinTwo, false_and, and_false, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_Ioi_embedFinTwo, add_assoc]
  simp only [extendPermTwo_embed, extendPermTwo_topOdd, extendPermTwo_topEven,
    embedFinTwo_lt_topOdd, embedFinTwo_lt_topEven, and_true, ite_pair_cancel, add_zero]
  exact Finset.sum_congr rfl fun _ _ => by simp only [embedFinTwo_lt_iff, embedFinTwo_val]

private theorem petalVassilievC2ThreeC_stabilize {n : ℕ} (K : PetalPermutationKnot n) :
    petalVassilievC2ThreeC (stabilizePetal K) = petalVassilievC2ThreeC K := by
  unfold petalVassilievC2ThreeC stabilizePetal
  rw [sum_fin_succTwo, sum_Ioi_topOdd_Ioi_zero, sum_Ioi_topEven_zero, add_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_Ioi_embedFinTwo, sum_Ioi_topEven_zero, add_zero, Ioi_topOddFin, Finset.sum_singleton,
    extendPermTwo_topEven, extendPermTwo_embed]
  simp only [not_topEven_lt_embedFinTwo, and_false, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_Ioi_embedFinTwo]
  simp only [extendPermTwo_topOdd, extendPermTwo_topEven, extendPermTwo_embed,
    not_topOdd_lt_embedFinTwo, not_topEven_lt_embedFinTwo, and_false, ↓reduceIte, add_zero]
  exact Finset.sum_congr rfl fun _ _ => by simp only [embedFinTwo_lt_iff, embedFinTwo_val]

/-- Trivial-pair stabilization preserves the second Vassiliev invariant `c₂`. -/
theorem petalVassilievC2_stabilizePetal {n : ℕ} (K : PetalPermutationKnot n) :
    petalVassilievC2 (stabilizePetal K) = petalVassilievC2 K := by
  simp only [petalVassilievC2, petalVassilievC2Four_stabilize, petalVassilievC2ThreeA_stabilize,
    petalVassilievC2ThreeB_stabilize, petalVassilievC2ThreeC_stabilize]

/-- Iterated trivial-pair stabilization preserves the second Vassiliev invariant `c₂`. -/
theorem petalVassilievC2_stabilizePetalIter {n : ℕ} (K : PetalPermutationKnot n) (k : ℕ) :
    petalVassilievC2 (stabilizePetalIter K k) = petalVassilievC2 K := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [stabilizePetalIter, petalVassilievC2_stabilizePetal, ih]

/-! ### Section 2: Concrete Petal Knots and Exact `S₃`, `S₅` Classifications -/

/-- The trivial petal diagram with `2 * n + 1` strands (identity permutation). -/
def unknotPetal (n : ℕ) : PetalPermutationKnot n := ⟨1⟩

/-- The unknot petal diagram has `c₂ = 0` for all `n : ℕ`. -/
theorem petalVassilievC2_unknotPetal (n : ℕ) : petalVassilievC2 (unknotPetal n) = 0 := by
  have h4 : petalVassilievC2Four (unknotPetal n) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ hj => Finset.sum_eq_zero fun _ hk =>
      Finset.sum_eq_zero fun _ _ => by
        simp only [Finset.mem_Ioi] at hj hk; simp [unknotPetal,
          not_lt.mpr (le_of_lt (lt_trans hj hk))]
  have h3a : petalVassilievC2ThreeA (unknotPetal n) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ hb => Finset.sum_eq_zero fun _ _ => by
      simp only [Finset.mem_Ioi] at hb; simp [unknotPetal, not_lt.mpr (le_of_lt hb)]
  have h3b : petalVassilievC2ThreeB (unknotPetal n) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ hb => Finset.sum_eq_zero fun _ _ => by
      simp only [Finset.mem_Ioi] at hb; simp [unknotPetal, not_lt.mpr (le_of_lt hb)]
  have h3c : petalVassilievC2ThreeC (unknotPetal n) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ hb => Finset.sum_eq_zero fun _ hc => by
      simp only [Finset.mem_Ioi] at hb hc; simp [unknotPetal,
        not_lt.mpr (le_of_lt (lt_trans hb hc))]
  rw [petalVassilievC2, h4, h3a, h3b, h3c]; ring

/-- Right-handed trefoil petal diagram `(0, 2, 4, 1, 3)` on `5` strands. -/
def trefoilPetal : PetalPermutationKnot 2 :=
  ⟨⟨![0, 2, 4, 1, 3], ![0, 3, 1, 4, 2], by decide, by decide⟩⟩

/-- Left-handed trefoil petal diagram `(0, 3, 1, 4, 2)` on `5` strands. -/
def leftTrefoilPetal : PetalPermutationKnot 2 :=
  ⟨⟨![0, 3, 1, 4, 2], ![0, 2, 4, 1, 3], by decide, by decide⟩⟩

/-- Figure-eight petal diagram `(0, 2, 4, 1, 6, 3, 5)` on `7` strands. -/
def figureEightPetal : PetalPermutationKnot 3 :=
  ⟨⟨![0, 2, 4, 1, 6, 3, 5], ![0, 3, 1, 5, 2, 6, 4], by decide, by decide⟩⟩

/-- Torus `(3, 4)` knot (`8₁₉`) petal diagram `(0, 3, 6, 2, 5, 1, 4)` on `7` strands. -/
def torus34Petal : PetalPermutationKnot 3 :=
  ⟨⟨![0, 3, 6, 2, 5, 1, 4], ![0, 5, 3, 1, 6, 4, 2], by decide, by decide⟩⟩

/-- The right-handed trefoil petal diagram has `c₂ = 1`. -/
theorem petalVassilievC2_trefoilPetal : petalVassilievC2 trefoilPetal = 1 := by decide
/-- The left-handed trefoil petal diagram has `c₂ = 1`. -/
theorem petalVassilievC2_leftTrefoilPetal : petalVassilievC2 leftTrefoilPetal = 1 := by decide
/-- The figure-eight petal diagram has `c₂ = -1`. -/
theorem petalVassilievC2_figureEightPetal : petalVassilievC2 figureEightPetal = -1 := by decide
/-- The `(3, 4)` torus knot petal diagram has `c₂ = 5`. -/
theorem petalVassilievC2_torus34Petal : petalVassilievC2 torus34Petal = 5 := by decide

/-- Every `3`-strand petal permutation knot (`n = 1`) has `c₂ = 0`. -/
theorem petalVassilievC2_eq_zero_of_n_eq_one (K : PetalPermutationKnot 1) :
    petalVassilievC2 K = 0 := by
  have h4 : petalVassilievC2Four K = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ hj =>
    Finset.sum_eq_zero fun _ hk => Finset.sum_eq_zero fun _ hl => by
      simp only [Finset.mem_Ioi, Fin.lt_def] at hj hk hl; omega
  rw [petalVassilievC2, h4, zero_add]
  have hne : K.perm 0 ≠ K.perm 2 := fun h => absurd (K.perm.injective h) (by decide)
  unfold petalVassilievC2ThreeA petalVassilievC2ThreeB petalVassilievC2ThreeC
  dsimp only [Nat.reduceMul, Nat.reduceAdd]
  simp only [Fin.sum_univ_three, (by decide : Finset.Ioi (0 : Fin 3) = {1, 2}),
    (by decide : Finset.Ioi (1 : Fin 3) = {2}), (by decide : Finset.Ioi (2 : Fin 3) = ∅),
    Finset.sum_empty, Finset.sum_singleton,
    Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))), add_zero,
    (by decide : Even ((0 : Fin 3).1)), (by decide : Odd ((1 : Fin 3).1)),
    (by decide : Even ((2 : Fin 3).1)), true_and]
  rcases lt_or_gt_of_ne hne with h02 | h20
  · by_cases h10 : K.perm 1 < K.perm 0
    · simp only [h10, h02, lt_trans h10 h02, not_lt.mpr (le_of_lt h02), and_true, and_false,
        ↓reduceIte]; decide
    · simp only [h10, not_lt.mpr (le_of_lt h02), false_and, and_false, ↓reduceIte]; ring
  · by_cases h12 : K.perm 1 < K.perm 2
    · simp only [lt_trans h12 h20, h12, h20, not_lt.mpr (le_of_lt h20), and_true, and_false,
        ↓reduceIte]; decide
    · simp only [h12, not_lt.mpr (le_of_lt h20), false_and, and_false, ↓reduceIte]; ring

private def c2Tuple5 (v0 v1 v2 v3 v4 : Fin 5) : ℤ :=
  (if v2 < v0 ∧ v1 < v3 then -1 else 0) + (if v2 < v0 ∧ v1 < v4 then 1 else 0) +
  (if v3 < v0 ∧ v1 < v4 then -1 else 0) + (if v3 < v0 ∧ v2 < v4 then 1 else 0) +
  (if v3 < v1 ∧ v2 < v4 then -1 else 0) +
  ((if v1 < v0 ∧ v0 < v2 then 1 else 0) + (if v1 < v0 ∧ v0 < v3 then -1 else 0) +
   (if v1 < v0 ∧ v0 < v4 then 1 else 0) + (if v2 < v0 ∧ v0 < v3 then 1 else 0) +
   (if v2 < v0 ∧ v0 < v4 then -1 else 0) + (if v3 < v0 ∧ v0 < v4 then 1 else 0) +
   (if v3 < v2 ∧ v2 < v4 then 1 else 0)) +
  ((if v1 < v0 ∧ v1 < v2 then -1 else 0) + (if v1 < v0 ∧ v1 < v3 then 1 else 0) +
   (if v1 < v0 ∧ v1 < v4 then -1 else 0) + (if v3 < v0 ∧ v3 < v4 then -1 else 0) +
   (if v3 < v1 ∧ v3 < v4 then 1 else 0) + (if v3 < v2 ∧ v3 < v4 then -1 else 0)) +
  ((if v1 < v2 ∧ v2 < v0 then 1 else 0) + (if v1 < v4 ∧ v4 < v0 then 1 else 0) +
   (if v2 < v4 ∧ v4 < v0 then -1 else 0) + (if v3 < v4 ∧ v4 < v0 then 1 else 0) +
   (if v2 < v4 ∧ v4 < v1 then 1 else 0) + (if v3 < v4 ∧ v4 < v1 then -1 else 0) +
   (if v3 < v4 ∧ v4 < v2 then 1 else 0))

private def isTrefoilTuple5 (v0 v1 v2 v3 v4 : Fin 5) : Bool :=
  (v1 == v0 + 2 && v2 == v0 + 4 && v3 == v0 + 1 && v4 == v0 + 3) ||
  (v1 == v0 + 3 && v2 == v0 + 1 && v3 == v0 + 4 && v4 == v0 + 2)

private theorem petalVassilievC2_eq_c2Tuple5 (K : PetalPermutationKnot 2) :
    petalVassilievC2 K = c2Tuple5 (K.perm 0) (K.perm 1) (K.perm 2) (K.perm 3) (K.perm 4) := by
  unfold petalVassilievC2 petalVassilievC2Four petalVassilievC2ThreeA
    petalVassilievC2ThreeB petalVassilievC2ThreeC c2Tuple5
  dsimp only [Nat.reduceMul, Nat.reduceAdd]
  simp only [Fin.sum_univ_five, (by decide : Finset.Ioi (0 : Fin 5) = {1, 2, 3, 4}),
    (by decide : Finset.Ioi (1 : Fin 5) = {2, 3, 4}), (by decide : Finset.Ioi (2 : Fin 5) = {3, 4}),
    (by decide : Finset.Ioi (3 : Fin 5) = {4}), (by decide : Finset.Ioi (4 : Fin 5) = ∅),
    Finset.sum_empty, Finset.sum_singleton,
    Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))), add_zero]
  norm_num
  simp only [(by decide : ¬ Odd 2), (by decide : Odd 3), (by decide : ¬ Even 3),
    (by decide : Even 4), true_and, false_and, ↓reduceIte, add_zero]; ring

private def distinct5 (v0 v1 v2 v3 v4 : Fin 5) : Bool :=
  v0 != v1 && v0 != v2 && v0 != v3 && v0 != v4 &&
  v1 != v2 && v1 != v3 && v1 != v4 && v2 != v3 && v2 != v4 && v3 != v4

private theorem c2Tuple5_eq_ite_all :
    ∀ v0 v1 v2 v3 v4 : Fin 5, distinct5 v0 v1 v2 v3 v4 = true →
      c2Tuple5 v0 v1 v2 v3 v4 = if isTrefoilTuple5 v0 v1 v2 v3 v4 = true then 1 else 0 := by decide

private def affineTrefoilPerm5 (a : Fin 5) (b : Bool) : Equiv.Perm (Fin 5) where
  toFun x := a + (if b then 2 else 3) * x
  invFun y := (if b then 3 else 2) * (y - a)
  left_inv x := by revert a b x; decide
  right_inv y := by revert a b y; decide

private theorem petalVassilievC2_eq_ite_n_eq_two (K : PetalPermutationKnot 2) :
    petalVassilievC2 K =
      if isTrefoilTuple5 (K.perm 0) (K.perm 1) (K.perm 2) (K.perm 3) (K.perm 4) = true
      then 1 else 0 := by
  rw [petalVassilievC2_eq_c2Tuple5]; apply c2Tuple5_eq_ite_all
  have hinj := K.perm.injective
  simp only [distinct5, Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    exact fun h => absurd (hinj h) (by decide)

/-- Every `5`-strand petal permutation knot (`n = 2`) satisfies `c₂ ∈ {0, 1}`. -/
theorem petalVassilievC2_mem_zero_one_of_n_eq_two (K : PetalPermutationKnot 2) :
    petalVassilievC2 K = 0 ∨ petalVassilievC2 K = 1 := by
  rw [petalVassilievC2_eq_ite_n_eq_two]; split_ifs; · exact Or.inr rfl
  · exact Or.inl rfl

private theorem petalVassilievC2_eq_one_iff_affine (K : PetalPermutationKnot 2) :
    petalVassilievC2 K = 1 ↔ ∃ p : Fin 5 × Bool, K = ⟨affineTrefoilPerm5 p.1 p.2⟩ := by
  rw [petalVassilievC2_eq_ite_n_eq_two]; constructor
  · intro h
    have ht : isTrefoilTuple5 (K.perm 0) (K.perm 1) (K.perm 2) (K.perm 3) (K.perm 4) = true := by
      by_contra hf; simp only [Bool.not_eq_true] at hf; simp [hf] at h
    simp only [isTrefoilTuple5, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
    rcases ht with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · exact ⟨(K.perm 0, true), by ext x; fin_cases x <;> simp [affineTrefoilPerm5, h1, h2, h3, h4]⟩
    · exact ⟨(K.perm 0, false), by ext x; fin_cases x <;> simp [affineTrefoilPerm5, h1, h2, h3, h4]⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    simp [(by revert a b; decide : isTrefoilTuple5 (affineTrefoilPerm5 a b 0)
      (affineTrefoilPerm5 a b 1) (affineTrefoilPerm5 a b 2) (affineTrefoilPerm5 a b 3)
      (affineTrefoilPerm5 a b 4) = true)]

/-- Exactly `10` of the `120` petal permutations in `S₅` have `c₂ = 1` (the `5` right-handed
and `5` left-handed trefoil diagrams). -/
theorem petalVassilievC2_card_one_n_eq_two :
    (Finset.univ.filter fun K : PetalPermutationKnot 2 => petalVassilievC2 K = 1).card = 10 := by
  let f : Fin 5 × Bool → PetalPermutationKnot 2 := fun p => ⟨affineTrefoilPerm5 p.1 p.2⟩
  have hfinj : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h0 := congrArg (fun K : PetalPermutationKnot 2 => K.perm 0) h
    have h1 := congrArg (fun K : PetalPermutationKnot 2 => K.perm 1) h
    have ha : a₁ = a₂ := by simpa [f, affineTrefoilPerm5] using h0
    subst ha; have hb : b₁ = b₂ := by revert a₁ b₁ b₂ h1; decide
    subst hb; rfl
  have hset : (Finset.univ.filter fun K : PetalPermutationKnot 2 => petalVassilievC2 K = 1) =
      Finset.univ.image f := by
    ext K; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    rw [petalVassilievC2_eq_one_iff_affine]
    exact ⟨fun ⟨p, hp⟩ => ⟨p, hp.symm⟩, fun ⟨p, hp⟩ => ⟨p, hp.symm⟩⟩
  rw [hset, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]

/-- Exactly `110` of the `120` petal permutations in `S₅` have `c₂ = 0`. -/
theorem petalVassilievC2_card_zero_n_eq_two :
    (Finset.univ.filter fun K : PetalPermutationKnot 2 => petalVassilievC2 K = 0).card = 110 := by
  let S0 := Finset.univ.filter fun K : PetalPermutationKnot 2 => petalVassilievC2 K = 0
  let S1 := Finset.univ.filter fun K : PetalPermutationKnot 2 => petalVassilievC2 K = 1
  have hdisj : Disjoint S0 S1 := by rw [Finset.disjoint_filter]; intro _ _ h0 h1; omega
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext K; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      S0, S1]; exact petalVassilievC2_mem_zero_one_of_n_eq_two K
  have hcard : S0.card + S1.card = Fintype.card (PetalPermutationKnot 2) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  rw [show S1.card = 10 from petalVassilievC2_card_one_n_eq_two, petalPermutationKnot_card] at hcard
  norm_num [Nat.factorial] at hcard; omega

/-! ### Section 3: Uniform Expectation, Variance, and Band-Sum Petal Chains -/

/-- Uniform expectation of the second Vassiliev invariant `c₂` over `PetalPermutationKnot n`. -/
noncomputable def uniformPetalMeanC2 (n : ℕ) : ℝ :=
  (∑ K : PetalPermutationKnot n, (petalVassilievC2 K : ℝ)) /
    (Fintype.card (PetalPermutationKnot n) : ℝ)

theorem uniformPetalMeanC2_def (n : ℕ) :
    uniformPetalMeanC2 n =
      (∑ K : PetalPermutationKnot n, (petalVassilievC2 K : ℝ)) /
        (Fintype.card (PetalPermutationKnot n) : ℝ) := by rfl

/-- Uniform variance of the second Vassiliev invariant `c₂` over `PetalPermutationKnot n`. -/
noncomputable def uniformPetalVarC2 (n : ℕ) : ℝ :=
  (∑ K : PetalPermutationKnot n, ((petalVassilievC2 K : ℝ) - uniformPetalMeanC2 n) ^ 2) /
    (Fintype.card (PetalPermutationKnot n) : ℝ)

theorem uniformPetalVarC2_def (n : ℕ) :
    uniformPetalVarC2 n =
      (∑ K : PetalPermutationKnot n, ((petalVassilievC2 K : ℝ) - uniformPetalMeanC2 n) ^ 2) /
        (Fintype.card (PetalPermutationKnot n) : ℝ) := by rfl

private theorem card_petal_pos (n : ℕ) : (0 : ℝ) < (Fintype.card (PetalPermutationKnot n) : ℝ) := by
  rw [petalPermutationKnot_card]; exact_mod_cast Nat.factorial_pos _

private theorem perm_card_bij_swap {α : Type*} [Fintype α] [DecidableEq α]
    (s : Equiv.Perm α) (P Q : Equiv.Perm α → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ σ, P σ ↔ Q (σ * s)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card :=
  Finset.card_bij (fun σ _ => σ * s)
    (fun σ hσ => by simp only [Finset.mem_filter, Finset.mem_univ,
      true_and] at hσ ⊢; exact (hPQ σ).mp hσ)
    (fun _ _ _ _ h => mul_right_cancel h)
    (fun τ hτ => ⟨τ * s⁻¹, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      exact (hPQ (τ * s⁻¹)).mpr (by simpa using hτ), by simp⟩)

private theorem perm_card_lt_two_disjoint {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
    {i j k l : α} (hij : i < j) (hjk : j < k) (hkl : k < l) :
    4 * (Finset.univ.filter fun σ : Equiv.Perm α => σ k < σ i ∧ σ j < σ l).card =
      Fintype.card (Equiv.Perm α) := by
  have hik : i ≠ k := ne_of_lt (lt_trans hij hjk)
  have hjl : j ≠ l := ne_of_lt (lt_trans hjk hkl)
  have hji : j ≠ i := ne_of_gt hij; have hjk' : j ≠ k := ne_of_lt hjk
  have hli : l ≠ i := ne_of_gt (lt_trans (lt_trans hij hjk) hkl); have hlk : l ≠ k := ne_of_gt hkl
  let f : Equiv.Perm α → Bool × Bool := fun σ => (decide (σ k < σ i), decide (σ j < σ l))
  have hfib : ∀ p : Bool × Bool,
      (Finset.univ.filter fun σ : Equiv.Perm α => f σ = p).card =
        (Finset.univ.filter fun σ : Equiv.Perm α => σ k < σ i ∧ σ j < σ l).card := by
    rintro ⟨b1, b2⟩
    let s1 : Equiv.Perm α := if b1 then 1 else Equiv.swap i k
    let s2 : Equiv.Perm α := if b2 then 1 else Equiv.swap j l
    refine perm_card_bij_swap (s1 * s2) _ _ fun σ => ?_
    have hsi : (σ * (s1 * s2)) i = if b1 then σ i else σ k := by
      cases b1 <;> cases b2 <;> simp [s1, s2, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hji.symm hli.symm]
    have hsk : (σ * (s1 * s2)) k = if b1 then σ k else σ i := by
      cases b1 <;> cases b2 <;> simp [s1, s2, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hjk'.symm hlk.symm]
    have hsj : (σ * (s1 * s2)) j = if b2 then σ j else σ l := by
      cases b1 <;> cases b2 <;> simp [s1, s2, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hji hjk', Equiv.swap_apply_of_ne_of_ne hli hlk]
    have hsl : (σ * (s1 * s2)) l = if b2 then σ l else σ j := by
      cases b1 <;> cases b2 <;> simp [s1, s2, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hji hjk', Equiv.swap_apply_of_ne_of_ne hli hlk]
    have hne1 : σ k ≠ σ i := σ.injective.ne hik.symm; have hne2 : σ j ≠ σ l := σ.injective.ne hjl
    cases b1 <;> cases b2 <;> simp [f, hsi, hsk, hsj, hsl, Prod.mk.injEq, decide_eq_true_eq,
      decide_eq_false_iff_not, not_lt, le_iff_lt_or_eq, hne1.symm, hne2.symm]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simp_rw [hfib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    smul_eq_mul] at hsum; omega

private theorem perm_card_triple_order {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
    {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    6 * (Finset.univ.filter fun σ : Equiv.Perm α => σ x < σ y ∧ σ y < σ z).card =
      Fintype.card (Equiv.Perm α) := by
  let S : α → α → α → Finset (Equiv.Perm α) :=
    fun u v w => Finset.univ.filter fun σ : Equiv.Perm α => σ u < σ v ∧ σ v < σ w
  have sw12 : ∀ {u v w : α}, u ≠ w → v ≠ w → (S u v w).card = (S v u w).card :=
    fun {u v w} huw hvw => perm_card_bij_swap (Equiv.swap u v) _ _ fun σ => by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm]
  have sw23 : ∀ {u v w : α}, u ≠ v → u ≠ w → (S u v w).card = (S u w v).card :=
    fun {u v w} huv huw => perm_card_bij_swap (Equiv.swap v w) _ _ fun σ => by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne huv huw]
  have c1 := sw23 hxy hxz; have c2 := sw12 hxz hyz; have c3 := sw23 hxy.symm hyz
  have c4 := sw12 hxy hyz.symm; have c5 := sw23 hxz.symm hyz.symm
  let cls : Equiv.Perm α → Fin 6 := fun σ =>
    if σ x < σ y ∧ σ y < σ z then 0 else if σ x < σ z ∧ σ z < σ y then 1
    else if σ y < σ x ∧ σ x < σ z then 2 else if σ y < σ z ∧ σ z < σ x then 3
    else if σ z < σ x ∧ σ x < σ y then 4 else 5
  have hcls : ∀ σ, (cls σ = 0 ↔ σ x < σ y ∧ σ y < σ z) ∧ (cls σ = 1 ↔ σ x < σ z ∧ σ z < σ y) ∧
      (cls σ = 2 ↔ σ y < σ x ∧ σ x < σ z) ∧ (cls σ = 3 ↔ σ y < σ z ∧ σ z < σ x) ∧
      (cls σ = 4 ↔ σ z < σ x ∧ σ x < σ y) ∧ (cls σ = 5 ↔ σ z < σ y ∧ σ y < σ x) := fun σ => by
    rcases lt_or_gt_of_ne (σ.injective.ne hxy) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (σ.injective.ne hyz) with h2 | h2 <;>
    rcases lt_or_gt_of_ne (σ.injective.ne hxz) with h3 | h3 <;>
    first | exact absurd (lt_trans h1 h2) (lt_asymm h3)
          | exact absurd (lt_trans h2 h1) (lt_asymm h3)
          | simp [cls, h1, h2, h3, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  have hfib : ∀ k : Fin 6, (Finset.univ.filter fun σ => cls σ = k).card = (S x y z).card := by
    intro k; fin_cases k
    · exact congrArg Finset.card (by ext σ; simp [S, (hcls σ).1])
    · rw [c1]; exact congrArg Finset.card (by ext σ; simp [S, (hcls σ).2.1])
    · rw [c2]; exact congrArg Finset.card (by ext σ; simp [S, (hcls σ).2.2.1])
    · rw [c2, c3]; exact congrArg Finset.card (by ext σ; simp [S, (hcls σ).2.2.2.1])
    · rw [c1, c4]; exact congrArg Finset.card (by ext σ; simp [S, (hcls σ).2.2.2.2.1])
    · rw [c1, c4, c5]; exact congrArg Finset.card (by ext σ; simp [S, (hcls σ).2.2.2.2.2])
  have hsum := Finset.card_eq_sum_card_fiberwise (f := cls) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simp_rw [hfib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  change 6 * (S x y z).card = Fintype.card (Equiv.Perm α); omega

private theorem perm_card_triple_min {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    3 * (Finset.univ.filter fun σ : Equiv.Perm α => σ b < σ a ∧ σ b < σ c).card =
      Fintype.card (Equiv.Perm α) := by
  set S1 := Finset.univ.filter fun σ : Equiv.Perm α => σ b < σ a ∧ σ a < σ c
  set S2 := Finset.univ.filter fun σ : Equiv.Perm α => σ b < σ c ∧ σ c < σ a
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact lt_asymm h1.2 h2.2
  have hunion : S1 ∪ S2 = Finset.univ.filter fun σ : Equiv.Perm α => σ b < σ a ∧ σ b < σ c := by
    ext σ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S1, S2]
    exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, lt_trans h1 h2⟩)
      (fun ⟨h1, h2⟩ => ⟨lt_trans h1 h2, h1⟩),
      fun ⟨h1, h2⟩ => (lt_or_gt_of_ne (σ.injective.ne hac)).elim (fun h3 => Or.inl ⟨h1, h3⟩)
        (fun h3 => Or.inr ⟨h2, h3⟩)⟩
  have h1 : 6 * S1.card = Fintype.card (Equiv.Perm α) := perm_card_triple_order hab.symm hac hbc
  have h2 : 6 * S2.card = Fintype.card (Equiv.Perm α) :=
    perm_card_triple_order hbc hac.symm hab.symm
  have hc : (Finset.univ.filter fun σ : Equiv.Perm α => σ b < σ a ∧
    σ b < σ c).card = S1.card + S2.card := by rw [← hunion, Finset.card_union_of_disjoint hdisj]
  omega

private theorem sum_neg_one_pow (n : ℕ) : ∑ x : Fin (2 * n + 1), (-1 : ℤ) ^ x.1 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_fin_succTwo]; simp only [embedFinTwo_val, topOddFin_val, topEvenFin_val, ih]
    rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, pow_succ]; ring

private theorem sum_even_count (n : ℕ) :
    (∑ a : Fin (2 * n + 1), if Even a.1 then (1 : ℤ) else 0) = (n : ℤ) + 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_fin_succTwo]
    have hno : ¬ Even (topOddFin n).1 := by
      simp only [topOddFin_val, Nat.not_even_iff_odd]; exact ⟨n, by omega⟩
    have hev : Even (topEvenFin n).1 := by simp only [topEvenFin_val]; exact ⟨n + 1, by omega⟩
    rw [show (∑ x : Fin (2 * n + 1), if Even (embedFinTwo n x).1 then (1 : ℤ) else 0) =
      (n : ℤ) + 1 from ih]; simp only [hno, hev, ↓reduceIte]; push_cast; ring

private theorem neg_one_pow_topPair (n : ℕ) :
    (-1 : ℤ) ^ ((topOddFin n).1 + (topEvenFin n).1) = -1 := by
  simp only [topOddFin_val, topEvenFin_val]
  rw [show 2 * n + 1 + (2 * n + 2) = 2 * (2 * n + 1) + 1 by omega, pow_succ, pow_mul]; norm_num

private theorem neg_one_pow_pair_zero (n m : ℕ) :
    (-1 : ℤ) ^ (m + (topOddFin n).1) + (-1 : ℤ) ^ (m + (topEvenFin n).1) = 0 := by
  rw [show m + (topEvenFin n).1 = (m + (topOddFin n).1) + 1 by
    simp only [topOddFin_val, topEvenFin_val]; omega, pow_succ]; ring

private theorem sum_Ioi_neg_one_pow (n : ℕ) :
    ∑ a : Fin (2 * n + 1), ∑ b ∈ Finset.Ioi a, (-1 : ℤ) ^ (a.1 + b.1) = -(n : ℤ) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_fin_succTwo, sum_Ioi_topEven_zero, add_zero, Ioi_topOddFin, Finset.sum_singleton,
      neg_one_pow_topPair]
    simp_rw [sum_Ioi_embedFinTwo, add_assoc, neg_one_pow_pair_zero, add_zero]
    rw [show (∑ a : Fin (2 * n + 1), ∑ b ∈ Finset.Ioi a,
      (-1 : ℤ) ^ ((embedFinTwo n a).1 + (embedFinTwo n b).1)) = -(n : ℤ) from ih]
    push_cast; ring

private def altSumFour (n : ℕ) : ℤ :=
  ∑ i : Fin (2 * n + 1), ∑ j ∈ Finset.Ioi i, ∑ k ∈ Finset.Ioi j, ∑ l ∈ Finset.Ioi k,
    -((-1 : ℤ) ^ (i.1 + j.1 + k.1 + l.1))
private def altSumThreeA (n : ℕ) : ℤ :=
  ∑ a : Fin (2 * n + 1), ∑ b ∈ Finset.Ioi a, ∑ c ∈ Finset.Ioi b,
    if Even a.1 then -((-1 : ℤ) ^ (b.1 + c.1)) else 0
private def altSumThreeB (n : ℕ) : ℤ :=
  ∑ a : Fin (2 * n + 1), ∑ b ∈ Finset.Ioi a, ∑ c ∈ Finset.Ioi b,
    if Odd b.1 then -((-1 : ℤ) ^ (a.1 + c.1)) else 0
private def altSumThreeC (n : ℕ) : ℤ :=
  ∑ a : Fin (2 * n + 1), ∑ b ∈ Finset.Ioi a, ∑ c ∈ Finset.Ioi b,
    if Even c.1 then -((-1 : ℤ) ^ (a.1 + b.1)) else 0

private theorem two_mul_altSumFour (n : ℕ) : 2 * altSumFour n = -(n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : altSumFour (n + 1) = altSumFour n - (n : ℤ) := by
      unfold altSumFour
      rw [sum_fin_succTwo, sum_Ioi_topOdd_Ioi_zero, sum_Ioi_topEven_zero, add_zero, add_zero]
      simp_rw [sum_Ioi_embedFinTwo, sum_Ioi_topOdd_Ioi_zero, sum_Ioi_topEven_zero,
        add_zero, Ioi_topOddFin, Finset.sum_singleton]
      have htop : ∀ i j : Fin (2 * n + 1), -((-1 : ℤ) ^ ((embedFinTwo n i).1 +
          (embedFinTwo n j).1 + (topOddFin n).1 + (topEvenFin n).1)) = (-1 : ℤ) ^ (i.1 + j.1) :=
        fun i j => by
          rw [show (embedFinTwo n i).1 + (embedFinTwo n j).1 + (topOddFin n).1 + (topEvenFin n).1 =
            (i.1 + j.1) + ((topOddFin n).1 + (topEvenFin n).1) by simp [embedFinTwo_val]; omega,
            pow_add, neg_one_pow_topPair]; ring
      have hc : ∀ i j k : Fin (2 * n + 1),
          -((-1 : ℤ) ^ ((embedFinTwo n i).1 + (embedFinTwo n j).1 + (embedFinTwo n k).1 +
            (topOddFin n).1)) + -((-1 : ℤ) ^ ((embedFinTwo n i).1 + (embedFinTwo n j).1 +
            (embedFinTwo n k).1 + (topEvenFin n).1)) = 0 := fun i j k => by
        have := neg_one_pow_pair_zero n ((embedFinTwo n i).1 + (embedFinTwo n j).1 +
          (embedFinTwo n k).1); linarith
      simp_rw [Int.add_assoc, hc, htop, add_zero, Finset.sum_add_distrib, sum_Ioi_neg_one_pow]
      change altSumFour n + -(n : ℤ) = altSumFour n - (n : ℤ); ring
    rw [hstep]; push_cast; linarith

private theorem two_mul_altSumThreeA (n : ℕ) : 2 * altSumThreeA n = (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : altSumThreeA (n + 1) = altSumThreeA n + ((n : ℤ) + 1) := by
      unfold altSumThreeA
      rw [sum_fin_succTwo, sum_Ioi_topOdd_Ioi_zero, sum_Ioi_topEven_zero, add_zero, add_zero]
      simp_rw [sum_Ioi_embedFinTwo, sum_Ioi_topEven_zero, add_zero, Ioi_topOddFin,
        Finset.sum_singleton, add_assoc, ite_pair_cancel, add_zero, neg_one_pow_topPair, neg_neg,
        Finset.sum_add_distrib]
      change altSumThreeA n + (∑ a : Fin (2 * n + 1), if Even a.1 then (1 : ℤ) else 0) =
        altSumThreeA n + ((n : ℤ) + 1)
      rw [sum_even_count]
    rw [hstep]; push_cast; linarith

private theorem altSumThreeB_eq (n : ℕ) : altSumThreeB n = -(n : ℤ) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : altSumThreeB (n + 1) = altSumThreeB n - 1 := by
      unfold altSumThreeB
      rw [sum_fin_succTwo, sum_Ioi_topOdd_Ioi_zero, sum_Ioi_topEven_zero, add_zero, add_zero]
      have hodd : Odd (topOddFin n).1 := by simp only [topOddFin_val]; exact ⟨n, by omega⟩
      have htop : ∀ a : Fin (2 * n + 1),
          -((-1 : ℤ) ^ ((embedFinTwo n a).1 + (topEvenFin n).1)) = -((-1 : ℤ) ^ a.1) := fun a => by
        simp only [embedFinTwo_val, topEvenFin_val]
        rw [show a.1 + (2 * n + 2) = a.1 + 2 * (n + 1) by omega, pow_add, pow_mul]; norm_num
      simp_rw [sum_Ioi_embedFinTwo, sum_Ioi_topEven_zero, add_zero, Ioi_topOddFin,
        Finset.sum_singleton, add_assoc, ite_pair_cancel, add_zero]
      simp only [hodd, ↓reduceIte, htop, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        sum_neg_one_pow]; change altSumThreeB n + -1 = altSumThreeB n - 1; ring
    rw [hstep, ih]; push_cast; ring

private theorem two_mul_altSumThreeC (n : ℕ) : 2 * altSumThreeC n = (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : altSumThreeC (n + 1) = altSumThreeC n + ((n : ℤ) + 1) := by
      unfold altSumThreeC
      rw [sum_fin_succTwo, sum_Ioi_topOdd_Ioi_zero, sum_Ioi_topEven_zero, add_zero, add_zero]
      have hno : ¬ Even (topOddFin n).1 := by
        simp only [topOddFin_val, Nat.not_even_iff_odd]; exact ⟨n, by omega⟩
      have hev : Even (topEvenFin n).1 := by simp only [topEvenFin_val]; exact ⟨n + 1, by omega⟩
      have htop : ∀ a : Fin (2 * n + 1),
          -((-1 : ℤ) ^ ((embedFinTwo n a).1 + (topOddFin n).1)) = (-1 : ℤ) ^ a.1 := fun a => by
        simp only [embedFinTwo_val, topOddFin_val]; rw [pow_add, pow_succ, pow_mul]; norm_num
      simp only [sum_Ioi_embedFinTwo, sum_Ioi_topEven_zero, add_zero, Ioi_topOddFin,
        Finset.sum_singleton, hno, hev, ↓reduceIte, htop, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, sum_neg_one_pow]
      change altSumThreeC n + -(∑ a : Fin (2 * n + 1), ∑ b ∈ Finset.Ioi a,
        (-1 : ℤ) ^ (a.1 + b.1)) + 1 = altSumThreeC n + ((n : ℤ) + 1)
      rw [sum_Ioi_neg_one_pow]; ring
    rw [hstep]; push_cast; linarith

private theorem sum_petal_ite_const (n : ℕ) (P : Equiv.Perm (Fin (2 * n + 1)) → Prop)
    [DecidablePred P] (d : ℕ) (hd : d * (Finset.univ.filter P).card =
      Fintype.card (Equiv.Perm (Fin (2 * n + 1)))) (hd0 : (d : ℝ) ≠ 0) (v : ℝ) :
    (∑ K : PetalPermutationKnot n, if P K.perm then v else 0) =
      ((Fintype.card (PetalPermutationKnot n) : ℝ) / (d : ℝ)) * v := by
  rw [Fintype.sum_equiv (petalPermutationEquiv n) (fun K => if P K.perm then v else 0)
    (fun σ => if P σ then v else 0) (fun _ => rfl)]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hN : (d : ℝ) * ((Finset.univ.filter P).card : ℝ) =
      (Fintype.card (PetalPermutationKnot n) : ℝ) := by
    rw [Fintype.card_congr (petalPermutationEquiv n)]; exact_mod_cast hd
  rw [show ((Finset.univ.filter P).card : ℝ) =
    (Fintype.card (PetalPermutationKnot n) : ℝ) / (d : ℝ) by field_simp [hd0]; linarith]

private theorem sum_petal_triple_symm (n d : ℕ) (hd0 : (d : ℝ) ≠ 0)
    (G : Fin (2 * n + 1) → Fin (2 * n + 1) → Fin (2 * n + 1) → Prop)
    [∀ a b c, Decidable (G a b c)]
    (Q : Fin (2 * n + 1) → Fin (2 * n + 1) → Fin (2 * n + 1) → Equiv.Perm (Fin (2 * n + 1)) → Prop)
    [∀ a b c σ, Decidable (Q a b c σ)]
    (v : Fin (2 * n + 1) → Fin (2 * n + 1) → Fin (2 * n + 1) → ℝ)
    (hcard : ∀ a b c, a < b → b < c →
      d * (Finset.univ.filter fun σ => Q a b c σ).card =
        Fintype.card (Equiv.Perm (Fin (2 * n + 1)))) :
    (∑ K : PetalPermutationKnot n, ∑ a : Fin (2 * n + 1), ∑ b ∈ Finset.Ioi a, ∑ c ∈ Finset.Ioi b,
      if G a b c ∧ Q a b c K.perm then v a b c else 0) =
    ((Fintype.card (PetalPermutationKnot n) : ℝ) / (d : ℝ)) *
      (∑ a : Fin (2 * n + 1), ∑ b ∈ Finset.Ioi a, ∑ c ∈ Finset.Ioi b,
        if G a b c then v a b c else 0) := by
  rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.univ)]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c hc => ?_
  simp only [Finset.mem_Ioi] at hb hc
  by_cases hg : G a b c
  · simp only [hg, true_and, ↓reduceIte]
    exact sum_petal_ite_const n (Q a b c) d (hcard a b c hb hc) hd0 (v a b c)
  · simp [hg]

/-- Exact general-`n` uniform expectation theorem (Even-Zohar–Hass–Linial–Nowik):
`𝔼[c₂] = n (n - 1) / 24` for every `n : ℕ`. -/
theorem uniformPetalMeanC2_eq (n : ℕ) :
    uniformPetalMeanC2 n = (n : ℝ) * ((n : ℝ) - 1) / 24 := by
  unfold uniformPetalMeanC2
  set N : ℝ := (Fintype.card (PetalPermutationKnot n) : ℝ)
  have hNne : N ≠ 0 := ne_of_gt (card_petal_pos n)
  have hS4 : ∑ K : PetalPermutationKnot n, (petalVassilievC2Four K : ℝ) =
      (N / 4) * (altSumFour n : ℝ) := by
    unfold petalVassilievC2Four altSumFour; push_cast
    rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.univ)]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl => ?_
    simp only [Finset.mem_Ioi] at hj hk hl
    simpa only [Nat.cast_ofNat] using sum_petal_ite_const n
      (fun σ => σ k < σ i ∧ σ j < σ l) 4 (perm_card_lt_two_disjoint hj hk hl) (by norm_num) _
  have hS3A : ∑ K : PetalPermutationKnot n, (petalVassilievC2ThreeA K : ℝ) =
      (N / 6) * (altSumThreeA n : ℝ) := by
    unfold petalVassilievC2ThreeA altSumThreeA; push_cast
    simpa only [Nat.cast_ofNat] using sum_petal_triple_symm n 6 (by norm_num)
      (fun a _ _ => Even a.1) (fun a b c σ => σ b < σ a ∧ σ a < σ c)
      (fun _ b c => -((-1 : ℝ) ^ (b.1 + c.1)))
      (fun _ _ _ hb hc => perm_card_triple_order (ne_of_gt hb) (ne_of_lt (lt_trans hb hc))
        (ne_of_lt hc))
  have hS3B : ∑ K : PetalPermutationKnot n, (petalVassilievC2ThreeB K : ℝ) =
      (N / 3) * (altSumThreeB n : ℝ) := by
    unfold petalVassilievC2ThreeB altSumThreeB; push_cast
    simpa only [Nat.cast_ofNat] using sum_petal_triple_symm n 3 (by norm_num)
      (fun _ b _ => Odd b.1) (fun a b c σ => σ b < σ a ∧ σ b < σ c)
      (fun a _ c => -((-1 : ℝ) ^ (a.1 + c.1)))
      (fun _ _ _ hb hc => perm_card_triple_min (ne_of_lt hb) (ne_of_lt hc)
        (ne_of_lt (lt_trans hb hc)))
  have hS3C : ∑ K : PetalPermutationKnot n, (petalVassilievC2ThreeC K : ℝ) =
      (N / 6) * (altSumThreeC n : ℝ) := by
    unfold petalVassilievC2ThreeC altSumThreeC; push_cast
    simpa only [Nat.cast_ofNat] using sum_petal_triple_symm n 6 (by norm_num)
      (fun _ _ c => Even c.1) (fun a b c σ => σ b < σ c ∧ σ c < σ a)
      (fun a b _ => -((-1 : ℝ) ^ (a.1 + b.1)))
      (fun _ _ _ hb hc => perm_card_triple_order (ne_of_lt hc) (ne_of_gt (lt_trans hb hc))
        (ne_of_gt hb))
  have hA4 : (2 : ℝ) * (altSumFour n : ℝ) = -(n : ℝ) * ((n : ℝ) - 1) := by
    exact_mod_cast two_mul_altSumFour n
  have hA3A : (2 : ℝ) * (altSumThreeA n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast two_mul_altSumThreeA n
  have hA3B : (altSumThreeB n : ℝ) = -(n : ℝ) := by exact_mod_cast altSumThreeB_eq n
  have hA3C : (2 : ℝ) * (altSumThreeC n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast two_mul_altSumThreeC n
  simp only [petalVassilievC2, Int.cast_add, Finset.sum_add_distrib]
  rw [hS4, hS3A, hS3B, hS3C, hA3B]; field_simp [hNne]; linarith

/-- The uniform variance of `c₂` on `S₃` (`n = 1`) vanishes identically. -/
theorem uniformPetalVarC2_one : uniformPetalVarC2 1 = 0 := by
  unfold uniformPetalVarC2; rw [uniformPetalMeanC2_eq]
  rw [Finset.sum_eq_zero fun K _ => by rw [petalVassilievC2_eq_zero_of_n_eq_one K]; norm_num,
    zero_div]

/-- Exact uniform variance of `c₂` on `S₅` (`n = 2`): `Var(c₂) = 11 / 144`. -/
theorem uniformPetalVarC2_two : uniformPetalVarC2 2 = 11 / 144 := by
  unfold uniformPetalVarC2; rw [uniformPetalMeanC2_eq]
  rw [show ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) / 24 = 1 / 12 by norm_num]
  let S0 := Finset.univ.filter fun K : PetalPermutationKnot 2 => petalVassilievC2 K = 0
  let S1 := Finset.univ.filter fun K : PetalPermutationKnot 2 => petalVassilievC2 K = 1
  have hdisj : Disjoint S0 S1 := by rw [Finset.disjoint_filter]; intro _ _ h0 h1; omega
  have hunion : S0 ∪ S1 = Finset.univ := by
    ext K; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      S0, S1]; exact petalVassilievC2_mem_zero_one_of_n_eq_two K
  rw [← hunion, Finset.sum_union hdisj,
    Finset.sum_congr rfl fun K hK => show ((petalVassilievC2 K : ℝ) - 1 / 12) ^ 2 = 1 / 144 by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S0] at hK; rw [hK]; norm_num,
    Finset.sum_congr rfl fun K hK => show ((petalVassilievC2 K : ℝ) - 1 / 12) ^ 2 = 121 / 144 by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1] at hK; rw [hK]; norm_num,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    show S0.card = 110 from petalVassilievC2_card_zero_n_eq_two,
    show S1.card = 10 from petalVassilievC2_card_one_n_eq_two, petalPermutationKnot_card]
  norm_num [Nat.factorial]

private theorem exists_petal_c2_one (n : ℕ) (hn : 2 ≤ n) :
    ∃ K : PetalPermutationKnot n, petalVassilievC2 K = 1 := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨trefoilPetal, petalVassilievC2_trefoilPetal⟩
  | succ _ _ ih => rcases ih with ⟨K, hK⟩; exact ⟨stabilizePetal K,
    by rw [petalVassilievC2_stabilizePetal, hK]⟩

/-- Strict positivity of the uniform variance of `c₂` for all `n ≥ 2`. -/
theorem uniformPetalVarC2_pos (n : ℕ) (hn : 2 ≤ n) : 0 < uniformPetalVarC2 n := by
  unfold uniformPetalVarC2; refine div_pos ?_ (card_petal_pos n)
  rcases exists_petal_c2_one n hn with ⟨K1, hK1⟩
  have hne : (petalVassilievC2 (unknotPetal n) : ℝ) ≠ (petalVassilievC2 K1 : ℝ) := by
    rw [petalVassilievC2_unknotPetal, hK1]; norm_num
  have hex : ∃ K : PetalPermutationKnot n, 0 < ((petalVassilievC2 K : ℝ) -
      uniformPetalMeanC2 n) ^ 2 := by
    by_cases h0 : (petalVassilievC2 (unknotPetal n) : ℝ) = uniformPetalMeanC2 n
    · exact ⟨K1, sq_pos_of_ne_zero (sub_ne_zero.mpr fun h1 => hne (h0.trans h1.symm))⟩
    · exact ⟨unknotPetal n, sq_pos_of_ne_zero (sub_ne_zero.mpr h0)⟩
  rcases hex with ⟨K, hKpos⟩
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨K, Finset.mem_univ K, hKpos⟩

/-- A band-sum / connected-sum chain of `m` independent petal permutation knots of order `n`. -/
abbrev PetalBandSumChain (n m : ℕ) := Fin m → PetalPermutationKnot n

/-- Additive second Vassiliev invariant `c₂` of a petal band-sum chain. -/
def chainVassilievC2 {n m : ℕ} (C : PetalBandSumChain n m) : ℤ :=
  ∑ r : Fin m, petalVassilievC2 (C r)

theorem chainVassilievC2_def {n m : ℕ} (C : PetalBandSumChain n m) :
    chainVassilievC2 C = ∑ r : Fin m, petalVassilievC2 (C r) := by rfl

/-- Uniform mean of `chainVassilievC2` over all `((2 * n + 1)!)^m` band-sum chains. -/
noncomputable def uniformChainMeanC2 (n m : ℕ) : ℝ :=
  (∑ C : PetalBandSumChain n m, (chainVassilievC2 C : ℝ)) /
    (Fintype.card (PetalBandSumChain n m) : ℝ)

theorem uniformChainMeanC2_def (n m : ℕ) :
    uniformChainMeanC2 n m =
      (∑ C : PetalBandSumChain n m, (chainVassilievC2 C : ℝ)) /
        (Fintype.card (PetalBandSumChain n m) : ℝ) := by rfl

/-- Uniform variance of `chainVassilievC2` over all `((2 * n + 1)!)^m` band-sum chains. -/
noncomputable def uniformChainVarC2 (n m : ℕ) : ℝ :=
  (∑ C : PetalBandSumChain n m, ((chainVassilievC2 C : ℝ) - uniformChainMeanC2 n m) ^ 2) /
    (Fintype.card (PetalBandSumChain n m) : ℝ)

theorem uniformChainVarC2_def (n m : ℕ) :
    uniformChainVarC2 n m =
      (∑ C : PetalBandSumChain n m, ((chainVassilievC2 C : ℝ) - uniformChainMeanC2 n m) ^ 2) /
        (Fintype.card (PetalBandSumChain n m) : ℝ) := by rfl

private theorem sum_pi_single_coord {α : Type*} [Fintype α] {m : ℕ} (h : α → ℝ) (r : Fin m) :
    (∑ C : Fin m → α, h (C r)) * (Fintype.card α : ℝ) =
      (Fintype.card α : ℝ) ^ m * (∑ x : α, h x) := by
  rw [Finset.sum_congr rfl fun C _ => (by simp [Finset.prod_ite_eq'] :
        h (C r) = ∏ i : Fin m, (fun j x => if j = r then h x else (1 : ℝ)) i (C i)),
    ← Fintype.prod_sum (fun j x => if j = r then h x else (1 : ℝ)),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  simp only [↓reduceIte]
  rw [Finset.prod_congr rfl fun i hi => show (∑ _x : α, if i = r then h _x else (1 : ℝ)) =
      (Fintype.card α : ℝ) by simp [(Finset.mem_erase.mp hi).1], Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
    mul_assoc, ← pow_succ, Nat.sub_add_cancel (by have := r.isLt; omega), mul_comm]

private theorem sum_pi_two_coords_zero {α : Type*} [Fintype α] {m : ℕ}
    (g : α → ℝ) (hg : ∑ x : α, g x = 0) {r s : Fin m} (hrs : r ≠ s) :
    ∑ C : Fin m → α, g (C r) * g (C s) = 0 := by
  rw [Finset.sum_congr rfl fun C _ => (show g (C r) * g (C s) = ∏ i : Fin m,
        (fun j x => if j = r then g x else if j = s then g x else (1 : ℝ)) i (C i) by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]; simp only [↓reduceIte]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)]
      simp only [hrs.symm, ↓reduceIte]
      rw [Finset.prod_eq_one fun i hi => by
        simp [(Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1],
        mul_one]),
    ← Fintype.prod_sum (fun j x => if j = r then g x else if j = s then g x else (1 : ℝ))]
  exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hg])

/-- Exact uniform expectation of `chainVassilievC2` on band-sum petal chains. -/
theorem uniformChainMeanC2_eq (n m : ℕ) :
    uniformChainMeanC2 n m = (m : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) / 24) := by
  rw [← uniformPetalMeanC2_eq n]; unfold uniformChainMeanC2 uniformPetalMeanC2 chainVassilievC2
  set N : ℝ := (Fintype.card (PetalPermutationKnot n) : ℝ)
  have hNne : N ≠ 0 := ne_of_gt (card_petal_pos n)
  rw [show (Fintype.card (PetalBandSumChain n m) : ℝ) = N ^ m by
    simp only [N, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow],
    show (∑ C : PetalBandSumChain n m, ((∑ r : Fin m, petalVassilievC2 (C r) : ℤ) : ℝ)) =
      ∑ r : Fin m, ∑ C : PetalBandSumChain n m, (petalVassilievC2 (C r) : ℝ) by
      push_cast; exact Finset.sum_comm]
  have hterm : ∀ r : Fin m, (∑ C : PetalBandSumChain n m, (petalVassilievC2 (C r) : ℝ)) =
      N ^ m * ((∑ K : PetalPermutationKnot n, (petalVassilievC2 K : ℝ)) / N) := fun r => by
    have h := sum_pi_single_coord (fun K : PetalPermutationKnot n => (petalVassilievC2 K : ℝ)) r
    field_simp [hNne] at h ⊢; linarith
  simp_rw [hterm]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [pow_ne_zero m hNne]

/-- Exact variance additivity of `chainVassilievC2` on independent band-sum petal chains. -/
theorem uniformChainVarC2_eq (n m : ℕ) : uniformChainVarC2 n m = (m : ℝ) * uniformPetalVarC2 n := by
  unfold uniformChainVarC2 uniformPetalVarC2
  rw [uniformChainMeanC2_eq, ← uniformPetalMeanC2_eq n]
  set μ : ℝ := uniformPetalMeanC2 n
  set N : ℝ := (Fintype.card (PetalPermutationKnot n) : ℝ)
  have hNne : N ≠ 0 := ne_of_gt (card_petal_pos n)
  rw [show (Fintype.card (PetalBandSumChain n m) : ℝ) = N ^ m by
    simp only [N, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]]
  let g : PetalPermutationKnot n → ℝ := fun K => (petalVassilievC2 K : ℝ) - μ
  have hg_sum : ∑ K : PetalPermutationKnot n, g K = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      μ, uniformPetalMeanC2]
    have hN' : (Fintype.card (PetalPermutationKnot n) : ℝ) ≠ 0 := hNne; field_simp [hN']; ring
  have hdiff : ∀ C : PetalBandSumChain n m,
      ((chainVassilievC2 C : ℝ) - (m : ℝ) * μ) ^ 2 = ∑ r : Fin m, ∑ s : Fin m, g (C r) * g (C s) :=
    fun C => by
      rw [show (chainVassilievC2 C : ℝ) - (m : ℝ) * μ = ∑ r : Fin m, g (C r) by
        unfold chainVassilievC2; push_cast
        simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul], sq, Finset.sum_mul_sum]
  simp_rw [hdiff]; rw [Finset.sum_comm]
  have hinner : ∀ r : Fin m, ∑ C : PetalBandSumChain n m, ∑ s : Fin m, g (C r) * g (C s) =
      N ^ m * ((∑ K : PetalPermutationKnot n, (g K) ^ 2) / N) := fun r => by
    rw [Finset.sum_comm, Finset.sum_eq_single r]
    · rw [Finset.sum_congr rfl fun C _ => (sq (g (C r))).symm]
      have h := sum_pi_single_coord (fun K : PetalPermutationKnot n => (g K) ^ 2) r
      field_simp [hNne] at h ⊢; linarith
    · intro s _ hsr; exact sum_pi_two_coords_zero g hg_sum hsr.symm
    · intro hr; exact absurd (Finset.mem_univ r) hr
  simp_rw [hinner]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change ((m : ℝ) * (N ^ m * ((∑ K : PetalPermutationKnot n, (g K) ^ 2) / N))) / N ^ m =
    (m : ℝ) * ((∑ K : PetalPermutationKnot n, (g K) ^ 2) / N)
  field_simp [pow_ne_zero m hNne]

/-- Exact mean `m / 12` for `S₅` petal band-sum chains of length `m`. -/
theorem uniformChainMeanC2_two (m : ℕ) : uniformChainMeanC2 2 m = (m : ℝ) / 12 := by
  rw [uniformChainMeanC2_eq]; ring

/-- Exact variance `11 * m / 144` for `S₅` petal band-sum chains of length `m`. -/
theorem uniformChainVarC2_two (m : ℕ) : uniformChainVarC2 2 m = 11 * (m : ℝ) / 144 := by
  rw [uniformChainVarC2_eq, uniformPetalVarC2_two]; ring

/-! ### Section 4: Random Crossing Chains and Kesten Pattern Exponential Decay -/

/-- A random local-crossing chain of length `n` over a finite local alphabet `α`. -/
abbrev RandomCrossingChain (α : Type*) (n : ℕ) := Fin n → α

/-- Product probability weight `∏ i, w (C i)` of a random crossing chain `C`. -/
def randomKnotChainWeight {α : Type*} (w : α → ℝ) {n : ℕ} (C : RandomCrossingChain α n) : ℝ :=
  ∏ i : Fin n, w (C i)

theorem randomKnotChainWeight_def {α : Type*} (w : α → ℝ) {n : ℕ}
    (C : RandomCrossingChain α n) :
    randomKnotChainWeight w C = ∏ i : Fin n, w (C i) := by rfl

/-- Total probability weight of an event `E` on random crossing chains of length `n`. -/
def randomKnotEventProb {α : Type*} [Fintype α] (w : α → ℝ) {n : ℕ}
    (E : RandomCrossingChain α n → Prop) [DecidablePred E] : ℝ :=
  ∑ C : RandomCrossingChain α n, if E C then randomKnotChainWeight w C else 0

theorem randomKnotEventProb_def {α : Type*} [Fintype α] (w : α → ℝ) {n : ℕ}
    (E : RandomCrossingChain α n → Prop) [DecidablePred E] :
    randomKnotEventProb w E =
      ∑ C : RandomCrossingChain α n, if E C then randomKnotChainWeight w C else 0 := by rfl

/-- Predicate asserting that a contiguous local pattern `P : Fin L → α` occurs in `C`. -/
def randomKnotContainsBlock {α : Type*} {n L : ℕ} (P : Fin L → α)
    (C : RandomCrossingChain α n) : Prop :=
  ∃ (k : ℕ) (hk : k + L ≤ n), ∀ j : Fin L, C ⟨k + j.1, by omega⟩ = P j

theorem randomKnotContainsBlock_iff {α : Type*} {n L : ℕ} (P : Fin L → α)
    (C : RandomCrossingChain α n) :
    randomKnotContainsBlock P C ↔
      ∃ (k : ℕ) (hk : k + L ≤ n), ∀ j : Fin L, C ⟨k + j.1, by omega⟩ = P j := by rfl

/-- Block probability weight `ε = ∏ j, w (P j)` of a local pattern `P : Fin L → α`. -/
def randomKnotBlockProb {α : Type*} (w : α → ℝ) {L : ℕ} (P : Fin L → α) : ℝ :=
  ∏ j : Fin L, w (P j)

theorem randomKnotBlockProb_def {α : Type*} (w : α → ℝ) {L : ℕ} (P : Fin L → α) :
    randomKnotBlockProb w P = ∏ j : Fin L, w (P j) := by rfl

private theorem sum_randomKnotChainWeight {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∑ a, w a = 1) (m : ℕ) :
    ∑ C : RandomCrossingChain α m, randomKnotChainWeight w C = 1 := by
  unfold randomKnotChainWeight
  rw [← Fintype.prod_sum (fun (_ : Fin m) (a : α) => w a)]; simp [hw]

private theorem block_mul_add_lt {n L : ℕ} (b : Fin (n / L)) (j : Fin L) :
    b.1 * L + j.1 < (n / L) * L := by
  have h := Nat.mul_le_mul_right L (Nat.succ_le_of_lt b.isLt)
  rw [Nat.succ_mul] at h; omega

private def blockSplitEquiv (n L : ℕ) (hL : 1 ≤ L) :
    Fin n ≃ (Fin (n / L) × Fin L) ⊕ Fin (n % L) where
  toFun x :=
    if h : x.1 < (n / L) * L then
      Sum.inl (⟨x.1 / L, (Nat.div_lt_iff_lt_mul (by omega)).mpr h⟩,
        ⟨x.1 % L, Nat.mod_lt _ (by omega)⟩)
    else Sum.inr ⟨x.1 - (n / L) * L, by
      have hdm := Nat.div_add_mod n L; rw [Nat.mul_comm] at hdm; omega⟩
  invFun
    | Sum.inl (b, j) => ⟨b.1 * L + j.1, by
        have hlt := block_mul_add_lt b j
        have hdm := Nat.div_add_mod n L; rw [Nat.mul_comm] at hdm; omega⟩
    | Sum.inr t => ⟨(n / L) * L + t.1, by
        have hdm := Nat.div_add_mod n L; rw [Nat.mul_comm] at hdm; omega⟩
  left_inv x := by
    dsimp only; split_ifs with h
    · exact Fin.ext (by have := Nat.div_add_mod x.1 L; rw [Nat.mul_comm] at this; exact this)
    · exact Fin.ext (by dsimp only; omega)
  right_inv
    | Sum.inl (b, j) => by
        dsimp only; simp only [block_mul_add_lt b j, ↓reduceDIte]; congr 1; ext
        · dsimp only; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
            Nat.div_eq_of_lt j.isLt, zero_add]
        · dsimp only; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt j.isLt]
    | Sum.inr t => by
        dsimp only; simp only [Nat.not_lt.mpr (Nat.le_add_right _ _), ↓reduceDIte]
        congr 1; ext; dsimp only; omega

/-- Block-partition Kesten pattern avoidance theorem: if every unknotted chain avoids the
local pattern `P` of length `L ≥ 1`, then the unknotting probability is at most
`(1 - ε) ^ (n / L)` where `ε = randomKnotBlockProb w P`. -/
theorem randomKnot_avoidBlock_prob_le {α : Type*} [Fintype α]
    (w : α → ℝ) (hw_nonneg : ∀ a, 0 ≤ w a) (hw_sum : ∑ a, w a = 1)
    {n L : ℕ} (hL : 1 ≤ L) (P : Fin L → α)
    (IsUnknotted : RandomCrossingChain α n → Prop) [DecidablePred IsUnknotted]
    (havoid : ∀ C, IsUnknotted C → ¬ randomKnotContainsBlock P C) :
    randomKnotEventProb w IsUnknotted ≤ (1 - randomKnotBlockProb w P) ^ (n / L) := by
  classical
  let e := blockSplitEquiv n L hL
  let φ : RandomCrossingChain α n ≃ ((Fin (n / L) → (Fin L → α)) × (Fin (n % L) → α)) :=
    { toFun := fun C => (fun b j => C (e.symm (Sum.inl (b, j))), fun t => C (e.symm (Sum.inr t)))
      invFun := fun p x => match e x with | Sum.inl (b, j) => p.1 b j | Sum.inr t => p.2 t
      left_inv := fun C => funext fun x => by
        dsimp only; cases h : e x with
        | inl bj => rcases bj with ⟨b, j⟩; dsimp only; rw [show e.symm (Sum.inl (b, j)) = x by
            rw [← h, e.symm_apply_apply]]
        | inr t => dsimp only; rw [show e.symm (Sum.inr t) = x by rw [← h, e.symm_apply_apply]]
      right_inv := fun p => by ext <;> simp [e.apply_symm_apply] }
  have hle_pt : ∀ C : RandomCrossingChain α n,
      (if IsUnknotted C then randomKnotChainWeight w C else 0) ≤
        (∏ b : Fin (n / L), if (φ C).1 b = P then 0 else randomKnotBlockProb w ((φ C).1 b)) *
          randomKnotChainWeight w (φ C).2 := fun C => by
    split_ifs with hU
    · have hwt : randomKnotChainWeight w C =
          (∏ b : Fin (n / L), randomKnotBlockProb w ((φ C).1 b)) *
            randomKnotChainWeight w (φ C).2 := by
        unfold randomKnotChainWeight randomKnotBlockProb
        rw [Fintype.prod_equiv e (fun x => w (C x)) (fun y => w (C (e.symm y))) (fun _ => by simp),
          Fintype.prod_sum_type, Fintype.prod_prod_type]; rfl
      have hne : ∀ b : Fin (n / L), (φ C).1 b ≠ P := fun b hEq => by
        apply havoid C hU
        have hdm := Nat.div_add_mod n L; rw [Nat.mul_comm] at hdm
        have hb := Nat.mul_le_mul_right L (Nat.succ_le_of_lt b.isLt); rw [Nat.succ_mul] at hb
        exact ⟨b.1 * L, by omega, fun j => congrFun hEq j⟩
      rw [hwt, Finset.prod_congr rfl fun b _ => ite_eq_right_iff.mpr fun hc => absurd hc (hne b)]
    · exact mul_nonneg (Finset.prod_nonneg fun _ _ => by
        split_ifs; · exact le_rfl
        · exact Finset.prod_nonneg fun _ _ => hw_nonneg _)
        (Finset.prod_nonneg fun _ _ => hw_nonneg _)
  calc randomKnotEventProb w IsUnknotted
      ≤ ∑ C : RandomCrossingChain α n,
          (∏ b : Fin (n / L), if (φ C).1 b = P then 0 else randomKnotBlockProb w ((φ C).1 b)) *
            randomKnotChainWeight w (φ C).2 := Finset.sum_le_sum fun C _ => hle_pt C
    _ = ∑ p : (Fin (n / L) → (Fin L → α)) × (Fin (n % L) → α),
          (∏ b : Fin (n / L), if p.1 b = P then 0 else randomKnotBlockProb w (p.1 b)) *
            randomKnotChainWeight w p.2 := Fintype.sum_equiv φ _ _ (fun _ => rfl)
    _ = (∑ B : Fin (n / L) → (Fin L → α),
          ∏ b : Fin (n / L), if B b = P then 0 else randomKnotBlockProb w (B b)) *
          (∑ R : Fin (n % L) → α, randomKnotChainWeight w R) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    _ = ∏ _b : Fin (n / L), ∑ x : Fin L → α, if x = P then 0 else randomKnotBlockProb w x := by
        rw [sum_randomKnotChainWeight w hw_sum, mul_one]
        exact (Fintype.prod_sum (fun (_ : Fin (n / L)) (x : Fin L → α) =>
          if x = P then 0 else randomKnotBlockProb w x)).symm
    _ = (1 - randomKnotBlockProb w P) ^ (n / L) := by
        have hblock : (∑ x : Fin L → α, if x = P then 0 else randomKnotBlockProb w x) =
            1 - randomKnotBlockProb w P := by
          have htot : ∑ x : Fin L → α, randomKnotBlockProb w x = 1 :=
            sum_randomKnotChainWeight w hw_sum L
          have hsplit : (∑ x : Fin L → α, randomKnotBlockProb w x) = randomKnotBlockProb w P +
              ∑ x : Fin L → α, if x = P then 0 else randomKnotBlockProb w x := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P)]
            congr 1; rw [Finset.sum_ite]; simp [Finset.filter_ne']
          linarith
        simp only [hblock, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Pure exponential decay envelope for `(1 - ε) ^ (n / L)` whenever `ε ∈ (0, 1]` and `L ≥ 1`. -/
theorem randomKnot_blockPower_expDecay {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {L : ℕ} (hL : 1 ≤ L) :
    ∃ C > 0, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ n : ℕ, (1 - ε) ^ (n / L) ≤ C * (1 - δ) ^ n := by
  by_cases h1 : ε = 1
  · subst h1
    refine ⟨(2 : ℝ) ^ L, by positivity, 1 / 2, by norm_num, by norm_num, fun n => ?_⟩
    rw [sub_self]; by_cases hlt : n < L
    · rw [Nat.div_eq_of_lt hlt, pow_zero,
        show (1 - (1 / 2 : ℝ)) ^ n = ((2 : ℝ) ^ n)⁻¹ by
          rw [show (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, inv_pow],
        ← div_eq_mul_inv, one_le_div (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (le_of_lt hlt)
    · rw [zero_pow (Nat.ne_of_gt (Nat.div_pos (by omega) (by omega)))]; positivity
  · have h1m_pos : 0 < 1 - ε := by linarith [lt_of_le_of_ne hε1 h1]
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    let ρ : ℝ := (1 - ε) ^ ((1 : ℝ) / (L : ℝ))
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos h1m_pos _
    have hρ_lt : ρ < 1 := Real.rpow_lt_one (le_of_lt h1m_pos) (by linarith) (by positivity)
    have hρL : ρ ^ L = 1 - ε := by
      dsimp only [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h1m_pos),
        one_div_mul_cancel (ne_of_gt hLpos), Real.rpow_one]
    refine ⟨(1 - ε)⁻¹, inv_pos.mpr h1m_pos, 1 - ρ, by linarith, by linarith, fun n => ?_⟩
    rw [show 1 - (1 - ρ) = ρ by ring, ← div_eq_inv_mul, le_div_iff₀ h1m_pos, ← hρL,
      ← pow_mul, ← pow_add]
    have hdm := Nat.div_add_mod n L; have hmod := Nat.mod_lt n (show 0 < L by omega)
    exact pow_le_pow_of_le_one (le_of_lt hρ_pos) (le_of_lt hρ_lt) (by omega)

/-- Frisch–Wasserman–Delbrück / Sumners–Whittington Kesten pattern theorem: for any random
crossing chain with a local knotted block `P` of length `L ≥ 1` and positive block probability,
the probability of being unknotted decays strictly exponentially in chain length `n`. -/
theorem randomKnotting_expDecay_unknotProb {α : Type*} [Fintype α]
    (w : α → ℝ) (hw_nonneg : ∀ a, 0 ≤ w a) (hw_sum : ∑ a, w a = 1)
    {L : ℕ} (hL : 1 ≤ L) (P : Fin L → α) (hε : 0 < randomKnotBlockProb w P)
    (IsUnknotted : ∀ n : ℕ, RandomCrossingChain α n → Prop) [∀ n, DecidablePred (IsUnknotted n)]
    (havoid : ∀ n (C : RandomCrossingChain α n), IsUnknotted n C → ¬ randomKnotContainsBlock P C) :
    ∃ C > 0, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ n : ℕ, randomKnotEventProb w (IsUnknotted n) ≤ C * (1 - δ) ^ n := by
  have hε1 : randomKnotBlockProb w P ≤ 1 := by
    have htot := sum_randomKnotChainWeight w hw_sum L
    have hle : randomKnotBlockProb w P ≤ ∑ C : RandomCrossingChain α L, randomKnotChainWeight w C :=
      Finset.single_le_sum (f := randomKnotChainWeight w)
        (fun _ _ => Finset.prod_nonneg fun _ _ => hw_nonneg _) (Finset.mem_univ P)
    linarith
  rcases randomKnot_blockPower_expDecay hε hε1 hL with ⟨C, hC, δ, hδ0, hδ1, hbd⟩
  exact ⟨C, hC, δ, hδ0, hδ1, fun n => le_trans
    (randomKnot_avoidBlock_prob_le w hw_nonneg hw_sum hL P (IsUnknotted n) (havoid n)) (hbd n)⟩

/-- Sharp unit-block (`L = 1`) exponential decay bound `(1 - w a) ^ n` with prefactor `1`. -/
theorem randomKnotting_expDecay_unknotProb_unitBlock {α : Type*} [Fintype α]
    (w : α → ℝ) (hw_nonneg : ∀ a, 0 ≤ w a) (hw_sum : ∑ a, w a = 1) (a : α) (n : ℕ)
    (IsUnknotted : RandomCrossingChain α n → Prop) [DecidablePred IsUnknotted]
    (havoid : ∀ C, IsUnknotted C → ¬ randomKnotContainsBlock (fun _ : Fin 1 => a) C) :
    randomKnotEventProb w IsUnknotted ≤ (1 - w a) ^ n := by
  simpa [randomKnotBlockProb] using randomKnot_avoidBlock_prob_le w hw_nonneg hw_sum (le_refl 1)
    (fun _ : Fin 1 => a) IsUnknotted havoid

/-- Concrete Instantiation 1 (`S₅` petal band-sum chains): the exact probability that a uniform
length-`m` band-sum chain of `5`-strand petal knots has `chainVassilievC2 = 0` is `(11/12)^m`. -/
theorem petalBandSum_two_zeroC2_prob (m : ℕ) :
    ((Finset.univ.filter fun C : PetalBandSumChain 2 m => chainVassilievC2 C = 0).card : ℝ) /
      (Fintype.card (PetalBandSumChain 2 m) : ℝ) = (11 / 12 : ℝ) ^ m := by
  let S0 : Finset (PetalPermutationKnot 2) :=
    Finset.univ.filter fun K : PetalPermutationKnot 2 => petalVassilievC2 K = 0
  have hiff : ∀ C : PetalBandSumChain 2 m,
      chainVassilievC2 C = 0 ↔ ∀ r : Fin m, C r ∈ S0 := fun C => by
    unfold chainVassilievC2
    have hnn : ∀ r ∈ (Finset.univ : Finset (Fin m)), (0 : ℤ) ≤ petalVassilievC2 (C r) :=
      fun r _ => by rcases petalVassilievC2_mem_zero_one_of_n_eq_two (C r) with h | h <;> omega
    rw [Finset.sum_eq_zero_iff_of_nonneg hnn]; simp [S0]
  have hfilt : (Finset.univ.filter fun C : PetalBandSumChain 2 m => chainVassilievC2 C = 0) =
      Fintype.piFinset (fun _ : Fin m => S0) := by ext C; simp [hiff, Fintype.mem_piFinset]
  rw [hfilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin, petalPermutationKnot_card]
  simp only [S0, petalVassilievC2_card_zero_n_eq_two, Nat.cast_pow]
  rw [← div_pow]; norm_num [Nat.factorial]

/-- Unknotting probability bound `(11/12)^m` for any `c₂`-detected unknot predicate on `S₅`
petal band-sum chains. -/
theorem petalBandSum_two_unknotProb_le (m : ℕ)
    (IsUnknotted : PetalBandSumChain 2 m → Prop) [DecidablePred IsUnknotted]
    (h : ∀ C, IsUnknotted C → chainVassilievC2 C = 0) :
    ((Finset.univ.filter IsUnknotted).card : ℝ) /
      (Fintype.card (PetalBandSumChain 2 m) : ℝ) ≤ (11 / 12 : ℝ) ^ m := by
  rw [← petalBandSum_two_zeroC2_prob m]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun C hC => ?_))
    (Nat.cast_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢; exact h C hC

/-- Positive three-crossing trefoil block `(true, true, true)` in a binary crossing chain. -/
def randomKnotBinaryTrefoilBlock : Fin 3 → Bool := ![true, true, true]

/-- Concrete Instantiation 2 (binary crossing chains): any event excluding `(true, true, true)`
has uniform probability at most `(7 / 8) ^ (n / 3)`. -/
theorem randomKnot_binaryTrefoilFree_prob_le (n : ℕ)
    (IsUnknotted : RandomCrossingChain Bool n → Prop) [DecidablePred IsUnknotted]
    (havoid : ∀ C, IsUnknotted C → ¬ randomKnotContainsBlock randomKnotBinaryTrefoilBlock C) :
    randomKnotEventProb (fun _ : Bool => (1 / 2 : ℝ)) IsUnknotted ≤ (7 / 8 : ℝ) ^ (n / 3) := by
  have h := randomKnot_avoidBlock_prob_le (fun _ : Bool => (1 / 2 : ℝ)) (fun _ => by norm_num)
    (by norm_num) (by decide : 1 ≤ 3) randomKnotBinaryTrefoilBlock IsUnknotted havoid
  have hp : 1 - randomKnotBlockProb (fun _ : Bool => (1 / 2 : ℝ)) randomKnotBinaryTrefoilBlock =
      7 / 8 := by unfold randomKnotBlockProb randomKnotBinaryTrefoilBlock; norm_num
  rwa [hp] at h

/-- Positive witness: every local pattern `P : Fin L → α` occurs in itself. -/
theorem randomKnotContainsBlock_self {α : Type*} {L : ℕ} (P : Fin L → α) :
    randomKnotContainsBlock P P := ⟨0, by omega, fun j => by simp⟩

/-- Concrete positive and negative witnesses for `randomKnotContainsBlock` on
`randomKnotBinaryTrefoilBlock`. -/
private theorem randomKnotContainsBlock_binaryTrefoil_witnesses :
    randomKnotContainsBlock randomKnotBinaryTrefoilBlock (fun _ : Fin 3 => true) ∧
      ¬ randomKnotContainsBlock randomKnotBinaryTrefoilBlock (fun _ : Fin 3 => false) := by
  refine ⟨⟨0, by omega, fun j => by fin_cases j <;> rfl⟩, fun ⟨k, hk, h⟩ => ?_⟩
  have h0 := h ⟨0, by decide⟩; simp [randomKnotBinaryTrefoilBlock] at h0

/-- Concrete non-vacuity instantiation of `randomKnotting_expDecay_unknotProb`: on uniform binary
chains, `∀ i, C i = false` avoids `randomKnotBinaryTrefoilBlock` with strictly positive
exponentially decaying probability. -/
private theorem randomKnotting_expDecay_binary_nonvacuity :
    ∃ C > 0, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ n : ℕ,
        0 < randomKnotEventProb (fun _ : Bool => (1 / 2 : ℝ))
          (fun C : RandomCrossingChain Bool n => ∀ i, C i = false) ∧
        randomKnotEventProb (fun _ : Bool => (1 / 2 : ℝ))
          (fun C : RandomCrossingChain Bool n => ∀ i, C i = false) ≤ C * (1 - δ) ^ n := by
  have hε : 0 < randomKnotBlockProb (fun _ : Bool => (1 / 2 : ℝ)) randomKnotBinaryTrefoilBlock := by
    unfold randomKnotBlockProb randomKnotBinaryTrefoilBlock; norm_num
  have havoid : ∀ n (C : RandomCrossingChain Bool n),
      (∀ i, C i = false) → ¬ randomKnotContainsBlock randomKnotBinaryTrefoilBlock C := by
    intro n C hC ⟨k, hk, hmatch⟩
    have h0 := hmatch ⟨0, by decide⟩
    rw [hC ⟨k + 0, by omega⟩] at h0; simp [randomKnotBinaryTrefoilBlock] at h0
  rcases randomKnotting_expDecay_unknotProb (fun _ : Bool => (1 / 2 : ℝ)) (fun _ => by norm_num)
      (by norm_num) (by decide : 1 ≤ 3) randomKnotBinaryTrefoilBlock hε
      (fun n C => ∀ i, C i = false) havoid with ⟨C, hC, δ, hδ0, hδ1, hbd⟩
  refine ⟨C, hC, δ, hδ0, hδ1, fun n => ⟨?_, hbd n⟩⟩
  rw [randomKnotEventProb_def]
  have hpos : 0 < randomKnotChainWeight (fun _ : Bool => (1 / 2 : ℝ)) (fun _ : Fin n => false) := by
    unfold randomKnotChainWeight; exact Finset.prod_pos fun _ _ => by norm_num
  have h1 := Finset.single_le_sum
    (f := fun K : RandomCrossingChain Bool n =>
      if ∀ i, K i = false then randomKnotChainWeight (fun _ : Bool => (1 / 2 : ℝ)) K else 0)
    (fun K _ => by
      split_ifs
      · unfold randomKnotChainWeight; exact Finset.prod_nonneg fun _ _ => by norm_num
      · exact le_rfl)
    (Finset.mem_univ (fun _ : Fin n => false))
  rw [ite_eq_left_iff.mpr fun h => absurd (fun _ => rfl) h] at h1
  exact lt_of_lt_of_le hpos h1

/-- Concrete Instantiation 3 (abstract Kesten–Sumners–Whittington growth-rate gap):
if `|U_n| ≤ C μ_U^n` and `|Ω_n| ≥ c μ_Ω^n` with `0 < μ_U < μ_Ω`, then
`|U_n| / |Ω_n| ≤ (C / c) (1 - δ)^n` with `δ = 1 - μ_U / μ_Ω ∈ (0, 1)`. -/
theorem kestenSumnersWhittington_expDecay {U Ω : ℕ → ℕ} {C c μU μΩ : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hμU : 0 < μU) (hμ : μU < μΩ)
    (hU : ∀ n, (U n : ℝ) ≤ C * μU ^ n) (hΩ : ∀ n, c * μΩ ^ n ≤ (Ω n : ℝ)) :
    let δ : ℝ := 1 - μU / μΩ
    0 < δ ∧ δ < 1 ∧ ∀ n : ℕ, (U n : ℝ) / (Ω n : ℝ) ≤ (C / c) * (1 - δ) ^ n := by
  have hμΩ : 0 < μΩ := lt_trans hμU hμ
  refine ⟨by rw [sub_pos, div_lt_one hμΩ]; exact hμ, by linarith [div_pos hμU hμΩ], fun n => ?_⟩
  rw [show 1 - (1 - μU / μΩ) = μU / μΩ by ring, div_pow]
  have hΩpos : 0 < (Ω n : ℝ) := lt_of_lt_of_le (by positivity) (hΩ n)
  calc (U n : ℝ) / (Ω n : ℝ) ≤ (C * μU ^ n) / (c * μΩ ^ n) := by
        rw [div_le_div_iff₀ hΩpos (by positivity)]
        exact le_trans (mul_le_mul_of_nonneg_right (hU n) (by positivity))
          (mul_le_mul_of_nonneg_left (hΩ n) (by positivity))
    _ = (C / c) * (μU ^ n / μΩ ^ n) := by ring

end
end PaperLib.KnotTheory.RandomKnot
