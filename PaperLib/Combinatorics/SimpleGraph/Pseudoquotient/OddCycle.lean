/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Pseudoquotient
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd Cycles as $Q$-Polynomial Distance-Regular Pseudoquotients

This module proves under standard Lean axioms that the odd cycle graph `cycleGraph (2 * d + 1)`
is:
1. Distance-regular of valency `2`, diameter `d`, and intersection array
   `PaperLib.SimpleGraph.oddCycleArray d` (`(2, 1, ..., 1; 1, ..., 1)`) for every `1 ≤ d`.
2. Equipped with the canonical cosine $Q$-sequence
   `i ↦ (2 / (2 * d + 1 : ℝ)) * Real.cos (2 * Real.pi * (i.val : ℝ) / (2 * d + 1 : ℝ))` and
   therefore $Q$-polynomial of diameter `d` for every `1 ≤ d`.
3. A Lewis pseudoquotient of diameter `d` with extended diameter `D = 2 * d + 1` for every
   `3 ≤ d`.

## Main definitions

- `PaperLib.SimpleGraph.oddCycleArray`: the intersection array `(2, 1, ..., 1; 1, ..., 1)` of
  `cycleGraph (2 * d + 1)`, with accessor lemmas `oddCycleArray_b`, `oddCycleArray_c`,
  `oddCycleArray_bVal_zero`, `oddCycleArray_bVal_of_pos`, and `oddCycleArray_cVal`.

## Main results

- `PaperLib.SimpleGraph.isDistanceRegular_cycleGraph_odd`
- `PaperLib.SimpleGraph.isQSequence_cycleGraph_odd`
- `PaperLib.SimpleGraph.isQPolynomial_cycleGraph_odd`
- `PaperLib.SimpleGraph.isPseudoquotientWith_cycleGraph_odd`
- `PaperLib.SimpleGraph.isPseudoquotient_cycleGraph_odd`

## References

- A. E. Brouwer, A. M. Cohen, and A. Neumaier, *Distance-Regular Graphs*, Springer (1989),
  doi:10.1007/978-3-642-74341-2.
- H. A. Lewis, *Homotopy in $Q$-polynomial distance-regular graphs*, *Discrete Mathematics*
  **223**(1–3) (2000), 189–206, doi:10.1016/s0012-365x(00)00045-5.

## Tags

simple graph, odd cycle, distance-regular graph, Q-polynomial, Q-sequence, Lewis pseudoquotient
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Distance-Regularity of Odd Cycles `cycleGraph (2 * d + 1)` -/

section DistanceRegularOddCycle

/-- Intersection array `(2, 1, ..., 1; 1, ..., 1)` of the odd cycle `cycleGraph (2 * d + 1)`. -/
@[expose] def oddCycleArray (d : ℕ) : IntersectionArray d where
  b i := if i.val = 0 then 2 else 1
  c _ := 1

/-- Entrywise forward intersection number formula for `oddCycleArray d`. -/
@[simp] theorem oddCycleArray_b (d : ℕ) (i : Fin d) :
    (oddCycleArray d).b i = if i.val = 0 then 2 else 1 := rfl

/-- Entrywise backward intersection number formula for `oddCycleArray d`. -/
@[simp] theorem oddCycleArray_c (d : ℕ) (i : Fin d) : (oddCycleArray d).c i = 1 := rfl

/-- Forward intersection number `b_0 = 2` for `oddCycleArray d` when `0 < d`. -/
theorem oddCycleArray_bVal_zero {d : ℕ} (hd : 0 < d) :
    (oddCycleArray d).bVal 0 = 2 := by
  simp [hd]

/-- Forward intersection number `b_l = 1` for `oddCycleArray d` when `0 < l < d`. -/
theorem oddCycleArray_bVal_of_pos {d l : ℕ} (hl0 : 0 < l) (hld : l < d) :
    (oddCycleArray d).bVal l = 1 := by
  simp [hld, hl0.ne']

/-- Backward intersection number `c_l = 1` for `oddCycleArray d` when `1 ≤ l ≤ d`. -/
theorem oddCycleArray_cVal {d l : ℕ} (hl0 : 0 < l) (hld : l ≤ d) :
    (oddCycleArray d).cVal l = 1 := by
  simp [hl0, hld]

private lemma cycleGraph_adj_add_two {m n : ℕ} (hn : n = m + 2) [NeZero n] {u v : Fin n} :
    (cycleGraph n).Adj u v ↔ u - v = 1 ∨ v - u = 1 := by
  subst hn; exact cycleGraph_adj

private lemma oddCycle_adj_iff {d : ℕ} (hd : 1 ≤ d) {u v : Fin (2 * d + 1)} :
    (cycleGraph (2 * d + 1)).Adj u v ↔ u - v = 1 ∨ v - u = 1 :=
  cycleGraph_adj_add_two (m := 2 * d - 1) (by omega)

private lemma cycleGraph_degree_add_three {m n : ℕ} (hn : n = m + 3) (v : Fin n) :
    (cycleGraph n).degree v = 2 := by
  subst hn; exact cycleGraph_degree_three_le

private def oddCycleDist (d : ℕ) (u v : Fin (2 * d + 1)) : ℕ :=
  min (v - u).val (u - v).val

private lemma oddCycleRot_map_rel_iff {d : ℕ} (hd : 1 ≤ d) (a u v : Fin (2 * d + 1)) :
    (cycleGraph (2 * d + 1)).Adj (u + a) (v + a) ↔ (cycleGraph (2 * d + 1)).Adj u v := by
  simp only [oddCycle_adj_iff hd, add_sub_add_right_eq_sub]

private def oddCycleRot {d : ℕ} (hd : 1 ≤ d) (a : Fin (2 * d + 1)) :
    cycleGraph (2 * d + 1) ≃g cycleGraph (2 * d + 1) where
  toEquiv := Equiv.addRight a
  map_rel_iff' {u v} := oddCycleRot_map_rel_iff hd a u v

private lemma oddCycleRot_apply {d : ℕ} (hd : 1 ≤ d) (a x : Fin (2 * d + 1)) :
    oddCycleRot hd a x = x + a := rfl

private lemma oddCycleDist_shift (d : ℕ) (u v a : Fin (2 * d + 1)) :
    oddCycleDist d (u + a) (v + a) = oddCycleDist d u v := by
  simp only [oddCycleDist, add_sub_add_right_eq_sub]

private lemma oddCycle_neg_val (d : ℕ) (w : Fin (2 * d + 1)) :
    (-w).val = if w.val = 0 then 0 else 2 * d + 1 - w.val := by
  rw [Fin.val_neg]
  by_cases hw : w.val = 0
  · have hw' : w = 0 := Fin.ext hw
    simp [hw']
  · have hw' : w ≠ 0 := fun h ↦ hw (congrArg Fin.val h)
    simp [hw, hw']

private lemma oddCycle_add_one_val {d : ℕ} (hd : 1 ≤ d) (w : Fin (2 * d + 1)) :
    (w + 1).val = if w.val = 2 * d then 0 else w.val + 1 := by
  have h1 : (1 : Fin (2 * d + 1)).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hlt := w.isLt
  rw [Fin.val_add, h1]
  split_ifs with h
  · simp [h]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma oddCycle_sub_one_val {d : ℕ} (hd : 1 ≤ d) (w : Fin (2 * d + 1)) :
    (w - 1).val = if w.val = 0 then 2 * d else w.val - 1 := by
  have h1 : (1 : Fin (2 * d + 1)).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hlt := w.isLt
  rw [Fin.val_sub, h1]
  split_ifs with h
  · simp [h]
  · have hsum : 2 * d + 1 - 1 + w.val = (2 * d + 1) + (w.val - 1) := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma oddCycleDist_zero_le (d : ℕ) (w : Fin (2 * d + 1)) :
    oddCycleDist d 0 w ≤ d := by
  simp only [oddCycleDist, sub_zero, zero_sub, oddCycle_neg_val]
  have hlt : w.val < 2 * d + 1 := w.isLt
  split_ifs <;> omega

private lemma oddCycleDist_le (d : ℕ) (u v : Fin (2 * d + 1)) :
    oddCycleDist d u v ≤ d := by
  rw [← oddCycleDist_shift d u v (-u), add_neg_cancel]
  exact oddCycleDist_zero_le d (v + -u)

private lemma oddCycle_walk_add {d : ℕ} (hd : 1 ≤ d) :
    ∀ (k : ℕ) (hk : k < 2 * d + 1),
      ∃ p : (cycleGraph (2 * d + 1)).Walk (0 : Fin (2 * d + 1)) ⟨k, hk⟩, p.length = k
  | 0, _ => ⟨Walk.nil, rfl⟩
  | k + 1, hk => by
    obtain ⟨p, hp⟩ := oddCycle_walk_add hd k (by omega)
    have hadj : (cycleGraph (2 * d + 1)).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
      rw [oddCycle_adj_iff hd]
      right
      ext
      have h1 : (1 : Fin (2 * d + 1)).val = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      rw [Fin.val_sub, h1]
      have hsum : 2 * d + 1 - k + (k + 1) = (2 * d + 1) + 1 := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact ⟨p.concat hadj, by simp [hp]⟩

private lemma oddCycle_walk_neg {d : ℕ} (hd : 1 ≤ d) :
    ∀ (k : ℕ) (hk : k < 2 * d + 1),
      ∃ p : (cycleGraph (2 * d + 1)).Walk (0 : Fin (2 * d + 1)) (-⟨k, hk⟩), p.length = k
  | 0, hk => by
    rw [show (-⟨0, hk⟩ : Fin (2 * d + 1)) = 0 from neg_zero]
    exact ⟨Walk.nil, rfl⟩
  | k + 1, hk => by
    obtain ⟨p, hp⟩ := oddCycle_walk_neg hd k (by omega)
    have hadj : (cycleGraph (2 * d + 1)).Adj (-⟨k, by omega⟩) (-⟨k + 1, hk⟩) := by
      rw [oddCycle_adj_iff hd]
      left
      rw [sub_neg_eq_add, neg_add_eq_sub]
      ext
      have h1 : (1 : Fin (2 * d + 1)).val = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      rw [Fin.val_sub, h1]
      have hsum : 2 * d + 1 - k + (k + 1) = (2 * d + 1) + 1 := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact ⟨p.concat hadj, by simp [hp]⟩

private lemma oddCycleDist_zero_add_one_le {d : ℕ} (hd : 1 ≤ d) (w : Fin (2 * d + 1)) :
    oddCycleDist d 0 (w + 1) ≤ oddCycleDist d 0 w + 1 := by
  simp only [oddCycleDist, sub_zero, zero_sub, oddCycle_neg_val, oddCycle_add_one_val hd]
  have hlt : w.val < 2 * d + 1 := w.isLt
  split_ifs <;> omega

private lemma oddCycleDist_zero_sub_one_le {d : ℕ} (hd : 1 ≤ d) (w : Fin (2 * d + 1)) :
    oddCycleDist d 0 (w - 1) ≤ oddCycleDist d 0 w + 1 := by
  simp only [oddCycleDist, sub_zero, zero_sub, oddCycle_neg_val, oddCycle_sub_one_val hd]
  have hlt : w.val < 2 * d + 1 := w.isLt
  split_ifs <;> omega

private lemma edist_cycleGraph_odd {d : ℕ} (hd : 1 ≤ d) (u v : Fin (2 * d + 1)) :
    (cycleGraph (2 * d + 1)).edist u v = (oddCycleDist d u v : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · have hshift := (oddCycleRot hd (-u)).edist_eq u v
    rw [oddCycleRot_apply, oddCycleRot_apply, add_neg_cancel] at hshift
    rw [← hshift, ← oddCycleDist_shift d u v (-u), add_neg_cancel]
    set w : Fin (2 * d + 1) := v + -u
    obtain ⟨p1, hp1⟩ := oddCycle_walk_add hd w.val w.isLt
    obtain ⟨p2, hp2⟩ := oddCycle_walk_neg hd (-w).val (-w).isLt
    have hle1 : (cycleGraph (2 * d + 1)).edist 0 w ≤ (w.val : ℕ∞) := by
      have h := p1.edist_le
      rw [hp1] at h
      exact h
    have hle2 : (cycleGraph (2 * d + 1)).edist 0 w ≤ ((-w).val : ℕ∞) := by
      have h := p2.edist_le
      rw [hp2, show (-⟨(-w).val, (-w).isLt⟩ : Fin (2 * d + 1)) = w from neg_neg w] at h
      exact h
    simp only [oddCycleDist, sub_zero, zero_sub]
    exact le_min hle1 hle2
  · rw [edist_eq_sInf]; refine le_sInf ?_; rintro _ ⟨p, rfl⟩
    suffices ∀ {a b : Fin (2 * d + 1)} (q : (cycleGraph (2 * d + 1)).Walk a b),
        oddCycleDist d a b ≤ q.length from Nat.cast_le.mpr (this p)
    intro a b q
    induction q with
    | nil => simp [oddCycleDist]
    | @cons x y z hxy _ ih =>
      have hadj : x - y = 1 ∨ y - x = 1 := (oddCycle_adj_iff hd).mp hxy
      have hstep : oddCycleDist d x z ≤ 1 + oddCycleDist d y z := by
        rw [← oddCycleDist_shift d x z (-y), ← oddCycleDist_shift d y z (-y), add_neg_cancel]
        set w : Fin (2 * d + 1) := z + -y
        rcases hadj with h | h
        · have hx : x + -y = 1 := by rw [← sub_eq_add_neg, h]
          have hzx : oddCycleDist d 1 w = oddCycleDist d 0 (w - 1) := by
            rw [← oddCycleDist_shift d 1 w (-1), add_neg_cancel, ← sub_eq_add_neg]
          rw [hx, hzx]; have := oddCycleDist_zero_sub_one_le hd w; omega
        · have hx : x + -y = -1 := by rw [← sub_eq_add_neg, ← neg_sub, h]
          have hzx : oddCycleDist d (-1) w = oddCycleDist d 0 (w + 1) := by
            rw [← oddCycleDist_shift d (-1) w 1, neg_add_cancel]
          rw [hx, hzx]; have := oddCycleDist_zero_add_one_le hd w; omega
      simp only [Walk.length_cons]; omega

private lemma dist_cycleGraph_odd {d : ℕ} (hd : 1 ≤ d) (u v : Fin (2 * d + 1)) :
    (cycleGraph (2 * d + 1)).dist u v = oddCycleDist d u v := by
  have h := (connected_cycleGraph_add_one (n := 2 * d) u v).coe_dist_eq_edist
  rw [edist_cycleGraph_odd hd] at h
  exact Nat.cast_injective h

private lemma diam_cycleGraph_odd {d : ℕ} (hd : 1 ≤ d) :
    (cycleGraph (2 * d + 1)).diam = d := by
  have hed : (cycleGraph (2 * d + 1)).ediam = d := by
    refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
    · rw [edist_cycleGraph_odd hd]; exact_mod_cast oddCycleDist_le d u v
    · let vd : Fin (2 * d + 1) := ⟨d, by omega⟩
      have h0d : (cycleGraph (2 * d + 1)).edist 0 vd = d := by
        rw [edist_cycleGraph_odd hd]
        have hmin : oddCycleDist d 0 vd = d := by
          simp only [oddCycleDist, sub_zero, zero_sub, oddCycle_neg_val]
          have hvd : vd.val = d := rfl
          split_ifs with h <;> omega
        rw [hmin]
      exact h0d ▸ edist_le_ediam
  rw [diam, hed]; rfl

private lemma oddCycle_adj_iff_eq {d : ℕ} (hd : 1 ≤ d) (w x : Fin (2 * d + 1)) :
    (cycleGraph (2 * d + 1)).Adj w x ↔ x = w - 1 ∨ x = w + 1 := by
  rw [oddCycle_adj_iff hd]
  constructor
  · rintro (h | h)
    · left; rw [← h]; abel
    · right; rw [← h]; abel
  · rintro (rfl | rfl)
    · left; abel
    · right; abel

private lemma oddCycle_sub_one_ne_add_one {d : ℕ} (hd : 1 ≤ d) (w : Fin (2 * d + 1)) :
    w - 1 ≠ w + 1 := by
  intro h
  have h1 : (-1 : Fin (2 * d + 1)) = 1 :=
    add_left_cancel (a := w) (by simpa [sub_eq_add_neg] using h)
  have h2 : ((1 : Fin (2 * d + 1)) + 1).val = (0 : Fin (2 * d + 1)).val := by
    have heq : (1 : Fin (2 * d + 1)) + 1 = 0 := by
      rw [show (1 : Fin (2 * d + 1)) + 1 = (-1) + 1 from congrArg (· + 1) h1.symm, neg_add_cancel]
    exact congrArg Fin.val heq
  have h1v : (1 : Fin (2 * d + 1)).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1v, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at h2
  omega

private lemma oddCycle_neighborSphereCount {d : ℕ} (hd : 1 ≤ d) (w : Fin (2 * d + 1)) (j : ℕ) :
    (cycleGraph (2 * d + 1)).neighborSphereCount 0 w j =
      (({w - 1, w + 1} : Finset (Fin (2 * d + 1))).filter fun x ↦
        oddCycleDist d 0 x = j).card := by
  have hconn : (cycleGraph (2 * d + 1)).Connected := connected_cycleGraph_add_one (n := 2 * d)
  rw [neighborSphereCount_eq_card_neighborSphereFinset]
  congr 1; ext x
  rw [hconn.mem_neighborSphereFinset_iff, dist_cycleGraph_odd hd, oddCycle_adj_iff_eq hd]
  simp [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]

private lemma oddCycle_neighbor_dist_cases {d : ℕ} (hd : 1 ≤ d) (w : Fin (2 * d + 1)) :
    (w = 0 ∧ oddCycleDist d 0 (w - 1) = 1 ∧ oddCycleDist d 0 (w + 1) = 1) ∨
    (1 ≤ w.val ∧ w.val ≤ d ∧ oddCycleDist d 0 w = w.val ∧
      oddCycleDist d 0 (w - 1) = w.val - 1 ∧
      oddCycleDist d 0 (w + 1) = if w.val < d then w.val + 1 else d) ∨
    (d + 1 ≤ w.val ∧ oddCycleDist d 0 w = 2 * d + 1 - w.val ∧
      oddCycleDist d 0 (w + 1) = 2 * d + 1 - w.val - 1 ∧
      oddCycleDist d 0 (w - 1) = if d + 1 < w.val then 2 * d + 1 - w.val + 1 else d) := by
  have hlt : w.val < 2 * d + 1 := w.isLt
  have hdist : ∀ z : Fin (2 * d + 1),
      oddCycleDist d 0 z = if z.val = 0 then 0 else min z.val (2 * d + 1 - z.val) := by
    intro z; simp only [oddCycleDist, sub_zero, zero_sub, oddCycle_neg_val]
    split_ifs with hz <;> simp [hz]
  by_cases hw0 : w.val = 0
  · left; refine ⟨Fin.ext hw0, ?_, ?_⟩
    · simp only [hdist, oddCycle_sub_one_val hd, hw0, ↓reduceIte]; split_ifs <;> omega
    · simp only [hdist, oddCycle_add_one_val hd, hw0]; split_ifs <;> omega
  · by_cases hwd : w.val ≤ d
    · right; left; refine ⟨Nat.pos_of_ne_zero hw0, hwd, ?_, ?_, ?_⟩
      · simp only [hdist, hw0, ↓reduceIte]; omega
      · simp only [hdist, oddCycle_sub_one_val hd, hw0, ↓reduceIte]; split_ifs <;> omega
      · have hw_ne : w.val ≠ 2 * d := by omega
        have hw1_ne : (w + 1).val ≠ 0 := by
          rw [oddCycle_add_one_val hd, ite_eq_right hw_ne]; omega
        rw [hdist, ite_eq_right hw1_ne, oddCycle_add_one_val hd, ite_eq_right hw_ne]
        split_ifs <;> omega
    · right; right; refine ⟨by omega, ?_, ?_, ?_⟩
      · simp only [hdist, hw0, ↓reduceIte]; omega
      · by_cases hw_end : w.val = 2 * d
        · simp only [hdist, oddCycle_add_one_val hd, hw_end, ↓reduceIte]; omega
        · have hw1_ne : (w + 1).val ≠ 0 := by
            rw [oddCycle_add_one_val hd, ite_eq_right hw_end]; omega
          rw [hdist, ite_eq_right hw1_ne, oddCycle_add_one_val hd, ite_eq_right hw_end]
          omega
      · simp only [hdist, oddCycle_sub_one_val hd, hw0, ↓reduceIte]; split_ifs <;> omega

private lemma card_filter_pair_eq_one_left {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (P : α → Prop) [DecidablePred P] (ha : P a) (hb : ¬ P b) :
    (({a, b} : Finset α).filter P).card = 1 := by
  have h : ({a, b} : Finset α).filter P = {a} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hx⟩
      · rfl
      · exact (hb hx).elim
    · rintro rfl; exact ⟨Or.inl rfl, ha⟩
  rw [h, Finset.card_singleton]

private lemma card_filter_pair_eq_one_right {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (P : α → Prop) [DecidablePred P] (ha : ¬ P a) (hb : P b) :
    (({a, b} : Finset α).filter P).card = 1 := by
  rw [Finset.pair_comm]
  exact card_filter_pair_eq_one_left hab.symm P hb ha

private lemma card_filter_pair_eq_two {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (P : α → Prop) [DecidablePred P] (ha : P a) (hb : P b) :
    (({a, b} : Finset α).filter P).card = 2 := by
  have h : ({a, b} : Finset α).filter P = {a, b} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      and_iff_left_iff_imp]
    rintro (rfl | rfl) <;> assumption
  rw [h, Finset.card_pair hab]

/-- Every odd cycle `cycleGraph (2 * d + 1)` (`1 ≤ d`) is distance-regular of valency `2`,
diameter `d`, and intersection array `oddCycleArray d`. -/
theorem isDistanceRegular_cycleGraph_odd {d : ℕ} (hd : 1 ≤ d) :
    (cycleGraph (2 * d + 1)).IsDistanceRegular 2 d (oddCycleArray d) := by
  have hconn : (cycleGraph (2 * d + 1)).Connected := connected_cycleGraph_add_one (n := 2 * d)
  have hshift_dist : ∀ u v : Fin (2 * d + 1),
      (cycleGraph (2 * d + 1)).dist u v = oddCycleDist d 0 (v - u) := fun u v ↦ by
    rw [dist_cycleGraph_odd hd, ← oddCycleDist_shift d u v (-u), add_neg_cancel, ← sub_eq_add_neg]
  have hshift_cnt : ∀ u v : Fin (2 * d + 1), ∀ j : ℕ,
      (cycleGraph (2 * d + 1)).neighborSphereCount u v j =
        (cycleGraph (2 * d + 1)).neighborSphereCount 0 (v - u) j := fun u v j ↦ by
    have h := ((oddCycleRot hd (-u)).neighborSphereCount_eq u v j).symm
    rwa [oddCycleRot_apply, oddCycleRot_apply, add_neg_cancel, ← sub_eq_add_neg] at h
  refine ⟨hconn, fun v ↦ ?_, diam_cycleGraph_odd hd, ?_, ?_⟩
  · rw [ncard_neighborSet]
    exact cycleGraph_degree_add_three (m := 2 * d - 2) (by omega) v
  · intro u v i huv
    rw [hshift_dist] at huv
    rw [hshift_cnt, oddCycle_neighborSphereCount hd]
    set w : Fin (2 * d + 1) := v - u
    have hne := oddCycle_sub_one_ne_add_one hd w
    have hi : i.val < d := i.isLt
    rcases oddCycle_neighbor_dist_cases hd w with
      ⟨hw0, _, _⟩ | ⟨_, hwd, hdw, hm1, hp1⟩ | ⟨_, hdw, hp1, hm1⟩
    · simp only [hw0, oddCycleDist, sub_self, Fin.val_zero, min_self] at huv; omega
    · have hw_eq : w.val = i.val + 1 := by omega
      change (({w - 1, w + 1} : Finset (Fin (2 * d + 1))).filter
        fun x ↦ oddCycleDist d 0 x = i.val).card = 1
      apply card_filter_pair_eq_one_left hne
      · rw [hm1]; omega
      · rw [hp1]; split_ifs <;> omega
    · change (({w - 1, w + 1} : Finset (Fin (2 * d + 1))).filter
        fun x ↦ oddCycleDist d 0 x = i.val).card = 1
      apply card_filter_pair_eq_one_right hne
      · rw [hm1]; split_ifs <;> omega
      · rw [hp1]; omega
  · intro u v i huv
    rw [hshift_dist] at huv
    rw [hshift_cnt, oddCycle_neighborSphereCount hd]
    set w : Fin (2 * d + 1) := v - u
    have hne := oddCycle_sub_one_ne_add_one hd w
    have hi : i.val < d := i.isLt
    rcases oddCycle_neighbor_dist_cases hd w with
      ⟨hw0, hm1, hp1⟩ | ⟨hw1, hwd, hdw, hm1, hp1⟩ | ⟨hwd, hdw, hp1, hm1⟩
    · have hi0 : i.val = 0 := by
        simp only [hw0, oddCycleDist, sub_self, Fin.val_zero, min_self] at huv; omega
      simp only [oddCycleArray, hi0, ↓reduceIte]
      exact card_filter_pair_eq_two hne _ hm1 hp1
    · have hi0 : i.val ≠ 0 := by omega
      have hlt_d : w.val < d := by omega
      simp only [oddCycleArray, hi0, ↓reduceIte]
      apply card_filter_pair_eq_one_right hne
      · rw [hm1]; omega
      · rw [hp1]; simp only [hlt_d, ↓reduceIte]; omega
    · have hi0 : i.val ≠ 0 := by omega
      have hgt_d1 : d + 1 < w.val := by omega
      simp only [oddCycleArray, hi0, ↓reduceIte]
      apply card_filter_pair_eq_one_left hne
      · rw [hm1]; simp only [hgt_d1, ↓reduceIte]; omega
      · rw [hp1]; omega

end DistanceRegularOddCycle

/-! ### 2. $Q$-Sequence and Bose–Mesner $Q$-Polynomiality of Odd Cycles -/

section QPolynomialOddCycle

private lemma odd_not_dvd_of_abs_lt {d : ℕ} {z : ℤ} (hz0 : z ≠ 0)
    (hz_lo : -(2 * (d : ℤ) + 1) < z) (hz_hi : z < 2 * (d : ℤ) + 1) :
    ¬ ((2 * d + 1 : ℕ) : ℤ) ∣ z := by
  rintro ⟨q, hq⟩
  push_cast at hq
  rcases le_or_gt q (-1) with hq1 | hq1
  · nlinarith
  · rcases eq_or_lt_of_le (by omega : 0 ≤ q) with rfl | hq2
    · simp_all
    · nlinarith

private lemma cos_two_pi_div_odd_ne_one {n : ℕ} (hn : 0 < n) {r : ℤ} (hr : ¬ (n : ℤ) ∣ r) :
    Real.cos (2 * Real.pi * (r : ℝ) / (n : ℝ)) ≠ 1 := by
  let q : ℤ := r / (n : ℤ)
  let m : ℤ := r % (n : ℤ)
  have hn_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hdiv : r = (n : ℤ) * q + m := by
    dsimp [q, m]; rw [Int.emod_def]; ring
  have hm0 : 0 ≤ m := Int.emod_nonneg r hn_pos.ne'
  have hmn : m < (n : ℤ) := Int.emod_lt_of_pos r hn_pos
  have hmne : m ≠ 0 := fun h ↦ hr ⟨q, by omega⟩
  have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ m)
  have hm_lt : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hshift : 2 * Real.pi * (r : ℝ) / (n : ℝ) =
      2 * Real.pi * (m : ℝ) / (n : ℝ) + (q : ℤ) * (2 * Real.pi) := by
    have hrR : (r : ℝ) = (n : ℝ) * (q : ℝ) + (m : ℝ) := by exact_mod_cast hdiv
    rw [hrR]; field_simp; ring
  rw [hshift, Real.cos_add_int_mul_two_pi]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlt1 : Real.cos (2 * Real.pi * (m : ℝ) / (n : ℝ)) < 1 := by
    by_cases hle : 2 * Real.pi * (m : ℝ) / (n : ℝ) ≤ Real.pi
    · have h0 : 0 < 2 * Real.pi * (m : ℝ) / (n : ℝ) := by positivity
      simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr hpi.le) ⟨h0.le, hle⟩ h0
    · push Not at hle
      have hpos : 0 < 2 * Real.pi - 2 * Real.pi * (m : ℝ) / (n : ℝ) := by
        have hlt2 : 2 * Real.pi * (m : ℝ) / (n : ℝ) < 2 * Real.pi := by
          rw [div_lt_iff₀ hnR]
          nlinarith [Real.pi_pos]
        linarith
      have hle_pi : 2 * Real.pi - 2 * Real.pi * (m : ℝ) / (n : ℝ) ≤ Real.pi := by linarith
      rw [← Real.cos_two_pi_sub]
      simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr hpi.le) ⟨hpos.le, hle_pi⟩ hpos
  exact hlt1.ne

private lemma sum_cos_odd_eq_zero {d : ℕ} (hd : 1 ≤ d) (φ : ℝ) {r : ℤ}
    (hr : ¬ ((2 * d + 1 : ℕ) : ℤ) ∣ r) :
    ∑ w : Fin (2 * d + 1),
      Real.cos (φ + 2 * Real.pi * (r : ℝ) * (w.val : ℝ) / (2 * d + 1 : ℝ)) = 0 := by
  set S : ℝ := ∑ w : Fin (2 * d + 1),
    Real.cos (φ + 2 * Real.pi * (r : ℝ) * (w.val : ℝ) / (2 * d + 1 : ℝ))
  have hn0 : (2 * (d : ℝ) + 1 : ℝ) ≠ 0 := by positivity
  have hplus : ∀ w : Fin (2 * d + 1),
      Real.cos (φ + 2 * Real.pi * (r : ℝ) * ((w + 1 : Fin (2 * d + 1)).val : ℝ) /
          (2 * d + 1 : ℝ)) =
        Real.cos (φ + 2 * Real.pi * (r : ℝ) * (w.val : ℝ) / (2 * d + 1 : ℝ) +
          2 * Real.pi * (r : ℝ) / (2 * d + 1 : ℝ)) := by
    intro w
    rw [oddCycle_add_one_val hd w]
    by_cases hw : w.val = 2 * d
    · have harg : φ + 2 * Real.pi * (r : ℝ) * ((if w.val = 2 * d then 0 else w.val + 1 : ℕ) : ℝ) /
          (2 * d + 1 : ℝ) =
          (φ + 2 * Real.pi * (r : ℝ) * (w.val : ℝ) / (2 * d + 1 : ℝ) +
            2 * Real.pi * (r : ℝ) / (2 * d + 1 : ℝ)) + ((-r : ℤ) : ℝ) * (2 * Real.pi) := by
        simp only [hw, ↓reduceIte, Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat]
        push_cast; field_simp; ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    · simp only [hw, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      congr 1; ring
  have hminus : ∀ w : Fin (2 * d + 1),
      Real.cos (φ + 2 * Real.pi * (r : ℝ) * ((w - 1 : Fin (2 * d + 1)).val : ℝ) /
          (2 * d + 1 : ℝ)) =
        Real.cos (φ + 2 * Real.pi * (r : ℝ) * (w.val : ℝ) / (2 * d + 1 : ℝ) -
          2 * Real.pi * (r : ℝ) / (2 * d + 1 : ℝ)) := by
    intro w
    rw [oddCycle_sub_one_val hd w]
    by_cases hw : w.val = 0
    · have harg : φ + 2 * Real.pi * (r : ℝ) * ((if w.val = 0 then 2 * d else w.val - 1 : ℕ) : ℝ) /
          (2 * d + 1 : ℝ) =
          (φ + 2 * Real.pi * (r : ℝ) * (w.val : ℝ) / (2 * d + 1 : ℝ) -
            2 * Real.pi * (r : ℝ) / (2 * d + 1 : ℝ)) + ((r : ℤ) : ℝ) * (2 * Real.pi) := by
        simp only [hw, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero]
        field_simp; ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    · have hw1 : 1 ≤ w.val := Nat.pos_of_ne_zero hw
      simp only [hw, ↓reduceIte, Nat.cast_sub hw1, Nat.cast_one]
      congr 1; ring
  have hSp : ∑ w : Fin (2 * d + 1),
      Real.cos (φ + 2 * Real.pi * (r : ℝ) * (w.val : ℝ) / (2 * d + 1 : ℝ) +
        2 * Real.pi * (r : ℝ) / (2 * d + 1 : ℝ)) = S := by
    simp_rw [← hplus]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin (2 * d + 1)))
      (fun w : Fin (2 * d + 1) ↦
        Real.cos (φ + 2 * Real.pi * (r : ℝ) * (w.val : ℝ) / (2 * d + 1 : ℝ)))
  have hSm : ∑ w : Fin (2 * d + 1),
      Real.cos (φ + 2 * Real.pi * (r : ℝ) * (w.val : ℝ) / (2 * d + 1 : ℝ) -
        2 * Real.pi * (r : ℝ) / (2 * d + 1 : ℝ)) = S := by
    simp_rw [← hminus]
    exact Equiv.sum_comp (Equiv.subRight (1 : Fin (2 * d + 1)))
      (fun w : Fin (2 * d + 1) ↦
        Real.cos (φ + 2 * Real.pi * (r : ℝ) * (w.val : ℝ) / (2 * d + 1 : ℝ)))
  have h2 : 2 * S * Real.cos (2 * Real.pi * (r : ℝ) / (2 * d + 1 : ℝ)) = 2 * S := by
    calc 2 * S * Real.cos (2 * Real.pi * (r : ℝ) / (2 * d + 1 : ℝ))
        = ∑ w : Fin (2 * d + 1),
            2 * Real.cos (φ + 2 * Real.pi * (r : ℝ) * (w.val : ℝ) / (2 * d + 1 : ℝ)) *
              Real.cos (2 * Real.pi * (r : ℝ) / (2 * d + 1 : ℝ)) := by
          rw [mul_assoc, mul_comm S, ← mul_assoc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ ↦ by ring
      _ = ∑ w : Fin (2 * d + 1),
            (Real.cos (φ + 2 * Real.pi * (r : ℝ) * (w.val : ℝ) / (2 * d + 1 : ℝ) +
                2 * Real.pi * (r : ℝ) / (2 * d + 1 : ℝ)) +
             Real.cos (φ + 2 * Real.pi * (r : ℝ) * (w.val : ℝ) / (2 * d + 1 : ℝ) -
                2 * Real.pi * (r : ℝ) / (2 * d + 1 : ℝ))) :=
          Finset.sum_congr rfl fun w _ ↦ by rw [Real.cos_add (φ + _), Real.cos_sub (φ + _)]; ring
      _ = S + S := by rw [Finset.sum_add_distrib, hSp, hSm]
      _ = 2 * S := by ring
  have hfac : S * (Real.cos (2 * Real.pi * (r : ℝ) / (2 * d + 1 : ℝ)) - 1) = 0 := by linarith
  have hne : Real.cos (2 * Real.pi * (r : ℝ) / (2 * d + 1 : ℝ)) ≠ 1 := by
    have := cos_two_pi_div_odd_ne_one (n := 2 * d + 1) (by omega) hr
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using this
  exact (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hne)

private lemma sum_d_cos_odd (d : ℕ) (hd : 1 ≤ d) {r : ℤ}
    (hr : ¬ ((2 * d + 1 : ℕ) : ℤ) ∣ r) :
    1 + 2 * ∑ j ∈ Finset.Icc 1 d,
      Real.cos (2 * Real.pi * (r : ℝ) * (j : ℝ) / (2 * d + 1 : ℝ)) = 0 := by
  have h := sum_cos_odd_eq_zero hd 0 hr
  simp only [zero_add] at h
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    Real.cos (2 * Real.pi * (r : ℝ) * (k : ℝ) / (2 * d + 1 : ℝ)))] at h
  have hsplit : ∑ k ∈ Finset.range (2 * d + 1),
      Real.cos (2 * Real.pi * (r : ℝ) * (k : ℝ) / (2 * (d : ℝ) + 1)) =
      Real.cos (2 * Real.pi * (r : ℝ) * ((0 : ℕ) : ℝ) / (2 * (d : ℝ) + 1)) +
        ∑ k ∈ Finset.Icc 1 (2 * d),
          Real.cos (2 * Real.pi * (r : ℝ) * (k : ℝ) / (2 * (d : ℝ) + 1)) := by
    have h0 : Finset.range (2 * d + 1) = insert 0 (Finset.Icc 1 (2 * d)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h0, Finset.sum_insert (by simp)]
  have hsplit2 : ∑ k ∈ Finset.Icc 1 (2 * d),
      Real.cos (2 * Real.pi * (r : ℝ) * (k : ℝ) / (2 * (d : ℝ) + 1)) =
      ∑ j ∈ Finset.Icc 1 d, Real.cos (2 * Real.pi * (r : ℝ) * (j : ℝ) / (2 * (d : ℝ) + 1)) +
        ∑ j ∈ Finset.Icc (d + 1) (2 * d),
          Real.cos (2 * Real.pi * (r : ℝ) * (j : ℝ) / (2 * (d : ℝ) + 1)) := by
    have hdisj : Disjoint (Finset.Icc 1 d) (Finset.Icc (d + 1) (2 * d)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2; omega
    have hunion : Finset.Icc 1 (2 * d) = Finset.Icc 1 d ∪ Finset.Icc (d + 1) (2 * d) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
  have hsym : ∑ j ∈ Finset.Icc (d + 1) (2 * d),
      Real.cos (2 * Real.pi * (r : ℝ) * (j : ℝ) / (2 * (d : ℝ) + 1)) =
      ∑ j ∈ Finset.Icc 1 d,
        Real.cos (2 * Real.pi * (r : ℝ) * (j : ℝ) / (2 * (d : ℝ) + 1)) := by
    refine Finset.sum_bij (fun j _ ↦ 2 * d + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro b hb; simp only [Finset.mem_Icc] at hb
      refine ⟨2 * d + 1 - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; simp only [Finset.mem_Icc] at hj
      have hjR : ((2 * d + 1 - j : ℕ) : ℝ) = 2 * (d : ℝ) + 1 - (j : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hn0 : (2 * (d : ℝ) + 1 : ℝ) ≠ 0 := by positivity
      have harg : 2 * Real.pi * (r : ℝ) * (j : ℝ) / (2 * (d : ℝ) + 1) =
          -(2 * Real.pi * (r : ℝ) * ((2 * d + 1 - j : ℕ) : ℝ) / (2 * (d : ℝ) + 1)) +
            ((r : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hjR]; field_simp; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have h0 : Real.cos (2 * Real.pi * (r : ℝ) * ((0 : ℕ) : ℝ) / (2 * (d : ℝ) + 1)) = 1 := by simp
  rw [hsplit, h0, hsplit2, hsym] at h
  linarith

private lemma cos_odd_fin_val (d k : ℕ) (u v : Fin (2 * d + 1)) :
    Real.cos (2 * Real.pi * (k : ℝ) * ((v - u).val : ℝ) / (2 * d + 1 : ℝ)) =
      Real.cos (2 * Real.pi * (k : ℝ) * ((v.val : ℝ) - (u.val : ℝ)) / (2 * d + 1 : ℝ)) := by
  have hn0 : (2 * (d : ℝ) + 1 : ℝ) ≠ 0 := by positivity
  by_cases h : u.val ≤ v.val
  · have hlt2 : v.val < 2 * d + 1 := v.isLt
    rw [show ((v - u).val : ℝ) = (v.val : ℝ) - (u.val : ℝ) by
      rw [show (v - u).val = v.val - u.val by
        rw [Fin.val_sub]
        have : 2 * d + 1 - u.val + v.val = (2 * d + 1) + (v.val - u.val) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)],
        Nat.cast_sub h]]
  · have hval : ((v - u).val : ℝ) = (v.val : ℝ) - (u.val : ℝ) + (2 * d + 1 : ℝ) := by
      have hlt1 : u.val < 2 * d + 1 := u.isLt
      have hlt2 : v.val < 2 * d + 1 := v.isLt
      rw [show (v - u).val = 2 * d + 1 + v.val - u.val by
        rw [Fin.val_sub]
        have hmod : (2 * d + 1 - u.val + v.val) % (2 * d + 1) =
            2 * d + 1 + v.val - u.val := by
          have : 2 * d + 1 - u.val + v.val = 2 * d + 1 + v.val - u.val := by omega
          rw [this]; exact Nat.mod_eq_of_lt (by omega)
        exact hmod,
        Nat.cast_sub (by omega)]
      push_cast; ring
    have harg : 2 * Real.pi * (k : ℝ) * ((v - u).val : ℝ) / (2 * d + 1 : ℝ) =
        2 * Real.pi * (k : ℝ) * ((v.val : ℝ) - (u.val : ℝ)) / (2 * d + 1 : ℝ) +
          ((k : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hval]; push_cast; field_simp
    rw [harg, Real.cos_add_int_mul_two_pi]

private lemma cos_odd_dist (d k : ℕ) (u v : Fin (2 * d + 1)) :
    Real.cos (2 * Real.pi * (k : ℝ) * (oddCycleDist d u v : ℝ) / (2 * d + 1 : ℝ)) =
      Real.cos (2 * Real.pi * (k : ℝ) * ((v - u).val : ℝ) / (2 * d + 1 : ℝ)) := by
  by_cases hle : (v - u).val ≤ (u - v).val
  · simp [oddCycleDist, min_eq_left hle]
  · rw [show oddCycleDist d u v = (u - v).val from min_eq_right (Nat.le_of_not_ge hle),
      cos_odd_fin_val, cos_odd_fin_val,
      show 2 * Real.pi * (k : ℝ) * ((u.val : ℝ) - (v.val : ℝ)) / (2 * d + 1 : ℝ) =
        -(2 * Real.pi * (k : ℝ) * ((v.val : ℝ) - (u.val : ℝ)) / (2 * d + 1 : ℝ)) by ring,
      Real.cos_neg]

private noncomputable def oddCycleIdem (d : ℕ) (j : Fin (d + 1)) :
    Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) ℝ :=
  if j = 0 then (1 / (2 * d + 1 : ℝ)) • Matrix.of (fun _ _ ↦ 1)
  else Matrix.of fun u v ↦
    (2 / (2 * d + 1 : ℝ)) *
      Real.cos (2 * Real.pi * (j.val : ℝ) * ((v - u).val : ℝ) / (2 * d + 1 : ℝ))

private noncomputable def oddCycleQMat (d : ℕ) : Fin (d + 1) → Fin (d + 1) → ℝ :=
  fun i j ↦ if j = 0 then 1 else
    2 * Real.cos (2 * Real.pi * (j.val : ℝ) * (i.val : ℝ) / (2 * d + 1 : ℝ))

private lemma oddCycleIdem_ne_zero (d : ℕ) (j : Fin (d + 1)) : oddCycleIdem d j ≠ 0 := by
  intro h0
  have hd := congrFun (congrFun h0 0) 0
  have hn_pos : (0 : ℝ) < 2 * d + 1 := by positivity
  by_cases hj : j = 0
  · subst hj
    simp only [oddCycleIdem, ↓reduceIte, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      mul_one, Matrix.zero_apply, one_div, inv_eq_zero] at hd
    exact hn_pos.ne' hd
  · simp only [oddCycleIdem, hj, ↓reduceIte, Matrix.of_apply, sub_self, Fin.val_zero,
      CharP.cast_eq_zero, mul_zero, zero_div, Real.cos_zero, mul_one, Matrix.zero_apply,
      div_eq_zero_iff, OfNat.ofNat_ne_zero, false_or] at hd
    exact hn_pos.ne' hd

private lemma oddCycleIdem_transpose (d : ℕ) (j : Fin (d + 1)) :
    (oddCycleIdem d j).transpose = oddCycleIdem d j := by
  ext u v
  by_cases hj : j = 0
  · subst hj; simp [oddCycleIdem]
  · simp only [Matrix.transpose_apply, oddCycleIdem, hj, ↓reduceIte, Matrix.of_apply]
    rw [cos_odd_fin_val, cos_odd_fin_val,
      show 2 * Real.pi * (j.val : ℝ) * ((u.val : ℝ) - (v.val : ℝ)) / (2 * d + 1 : ℝ) =
        -(2 * Real.pi * (j.val : ℝ) * ((v.val : ℝ) - (u.val : ℝ)) / (2 * d + 1 : ℝ)) by ring,
      Real.cos_neg]

private lemma oddCycleIdem_mul {d : ℕ} (hd : 1 ≤ d) (j k : Fin (d + 1)) :
    oddCycleIdem d j * oddCycleIdem d k = if j = k then oddCycleIdem d j else 0 := by
  ext u v; rw [Matrix.mul_apply]
  have hn0 : (2 * (d : ℝ) + 1 : ℝ) ≠ 0 := by positivity
  by_cases hj : j = 0 <;> by_cases hk : k = 0
  · subst hj; subst hk
    simp only [oddCycleIdem, ↓reduceIte, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  · subst hj
    have hne : (0 : Fin (d + 1)) ≠ k := Ne.symm hk
    have hk1 : 1 ≤ k.val ∧ k.val ≤ d := ⟨Nat.pos_of_ne_zero (fun h ↦ hk (Fin.ext h)), by omega⟩
    have hndiv : ¬ ((2 * d + 1 : ℕ) : ℤ) ∣ (-(k.val : ℤ)) :=
      odd_not_dvd_of_abs_lt (by omega) (by omega) (by omega)
    simp only [oddCycleIdem, ↓reduceIte, hk, hne, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_one, Matrix.zero_apply]
    simp_rw [cos_odd_fin_val]
    have hsum : ∑ w : Fin (2 * d + 1),
        Real.cos (2 * Real.pi * (k.val : ℝ) * ((v.val : ℝ) - (w.val : ℝ)) /
          (2 * d + 1 : ℝ)) = 0 := by
      rw [← sum_cos_odd_eq_zero hd (2 * Real.pi * (k.val : ℝ) * (v.val : ℝ) /
        (2 * d + 1 : ℝ)) hndiv]
      exact Finset.sum_congr rfl fun w _ ↦ congrArg Real.cos (by push_cast; ring)
    have hfac : (∑ w : Fin (2 * d + 1), (1 / (2 * d + 1 : ℝ)) * ((2 / (2 * d + 1 : ℝ)) *
        Real.cos (2 * Real.pi * (k.val : ℝ) * ((v.val : ℝ) - (w.val : ℝ)) /
          (2 * d + 1 : ℝ)))) =
        (2 / (2 * d + 1 : ℝ) ^ 2) * ∑ w : Fin (2 * d + 1),
          Real.cos (2 * Real.pi * (k.val : ℝ) * ((v.val : ℝ) - (w.val : ℝ)) /
            (2 * d + 1 : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by field_simp
    rw [hfac, hsum, mul_zero]
  · subst hk
    have hj1 : 1 ≤ j.val ∧ j.val ≤ d := ⟨Nat.pos_of_ne_zero (fun h ↦ hj (Fin.ext h)), by omega⟩
    have hndiv : ¬ ((2 * d + 1 : ℕ) : ℤ) ∣ (j.val : ℤ) :=
      odd_not_dvd_of_abs_lt (by omega) (by omega) (by omega)
    simp only [oddCycleIdem, ↓reduceIte, hj, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_one, Matrix.zero_apply]
    simp_rw [cos_odd_fin_val]
    have hsum : ∑ w : Fin (2 * d + 1),
        Real.cos (2 * Real.pi * (j.val : ℝ) * ((w.val : ℝ) - (u.val : ℝ)) /
          (2 * d + 1 : ℝ)) = 0 := by
      rw [← sum_cos_odd_eq_zero hd (-(2 * Real.pi * (j.val : ℝ) * (u.val : ℝ) /
        (2 * d + 1 : ℝ))) hndiv]
      exact Finset.sum_congr rfl fun w _ ↦ congrArg Real.cos (by push_cast; ring)
    have hfac : (∑ w : Fin (2 * d + 1), (2 / (2 * d + 1 : ℝ)) *
        Real.cos (2 * Real.pi * (j.val : ℝ) * ((w.val : ℝ) - (u.val : ℝ)) /
          (2 * d + 1 : ℝ)) * (1 / (2 * d + 1 : ℝ))) =
        (2 / (2 * d + 1 : ℝ) ^ 2) * ∑ w : Fin (2 * d + 1),
          Real.cos (2 * Real.pi * (j.val : ℝ) * ((w.val : ℝ) - (u.val : ℝ)) /
            (2 * d + 1 : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by field_simp
    rw [hfac, hsum, mul_zero]
  · simp only [oddCycleIdem, hj, hk, ↓reduceIte, Matrix.of_apply]
    simp_rw [cos_odd_fin_val]
    have hsplit : ∀ w : Fin (2 * d + 1),
        (2 / (2 * d + 1 : ℝ)) * Real.cos (2 * Real.pi * (j.val : ℝ) *
            ((w.val : ℝ) - (u.val : ℝ)) / (2 * d + 1 : ℝ)) *
          ((2 / (2 * d + 1 : ℝ)) * Real.cos (2 * Real.pi * (k.val : ℝ) *
            ((v.val : ℝ) - (w.val : ℝ)) / (2 * d + 1 : ℝ))) =
        (2 / (2 * d + 1 : ℝ) ^ 2) *
          (Real.cos (2 * Real.pi * (j.val : ℝ) * ((w.val : ℝ) - (u.val : ℝ)) / (2 * d + 1 : ℝ) +
              2 * Real.pi * (k.val : ℝ) * ((v.val : ℝ) - (w.val : ℝ)) / (2 * d + 1 : ℝ)) +
           Real.cos (2 * Real.pi * (j.val : ℝ) * ((w.val : ℝ) - (u.val : ℝ)) / (2 * d + 1 : ℝ) -
              2 * Real.pi * (k.val : ℝ) * ((v.val : ℝ) - (w.val : ℝ)) / (2 * d + 1 : ℝ))) :=
      fun w ↦ by rw [Real.cos_add, Real.cos_sub]; field_simp; ring
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hj1 : 1 ≤ j.val ∧ j.val ≤ d := ⟨Nat.pos_of_ne_zero (fun h ↦ hj (Fin.ext h)), by omega⟩
    have hk1 : 1 ≤ k.val ∧ k.val ≤ d := ⟨Nat.pos_of_ne_zero (fun h ↦ hk (Fin.ext h)), by omega⟩
    have hsum_add_zero : ∑ w : Fin (2 * d + 1),
        Real.cos (2 * Real.pi * (j.val : ℝ) * ((w.val : ℝ) - (u.val : ℝ)) / (2 * d + 1 : ℝ) -
          2 * Real.pi * (k.val : ℝ) * ((v.val : ℝ) - (w.val : ℝ)) / (2 * d + 1 : ℝ)) = 0 := by
      have hndiv : ¬ ((2 * d + 1 : ℕ) : ℤ) ∣ ((j.val : ℤ) + (k.val : ℤ)) :=
        odd_not_dvd_of_abs_lt (by omega) (by omega) (by omega)
      rw [← sum_cos_odd_eq_zero hd
        (-(2 * Real.pi * ((j.val : ℝ) * (u.val : ℝ) + (k.val : ℝ) * (v.val : ℝ)) /
          (2 * d + 1 : ℝ))) hndiv]
      exact Finset.sum_congr rfl fun w _ ↦ congrArg Real.cos (by push_cast; ring)
    rw [hsum_add_zero, add_zero]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, Matrix.of_apply]
      have hconst : ∀ w : Fin (2 * d + 1),
          2 * Real.pi * (j.val : ℝ) * ((w.val : ℝ) - (u.val : ℝ)) / (2 * d + 1 : ℝ) +
            2 * Real.pi * (j.val : ℝ) * ((v.val : ℝ) - (w.val : ℝ)) / (2 * d + 1 : ℝ) =
          2 * Real.pi * (j.val : ℝ) * ((v.val : ℝ) - (u.val : ℝ)) / (2 * d + 1 : ℝ) :=
        fun w ↦ by ring
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp
    · simp only [hjk, ↓reduceIte, Matrix.zero_apply]
      have hne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
      have hndiv : ¬ ((2 * d + 1 : ℕ) : ℤ) ∣ ((j.val : ℤ) - (k.val : ℤ)) :=
        odd_not_dvd_of_abs_lt (by omega) (by omega) (by omega)
      have hsum_diff : ∑ w : Fin (2 * d + 1),
          Real.cos (2 * Real.pi * (j.val : ℝ) * ((w.val : ℝ) - (u.val : ℝ)) / (2 * d + 1 : ℝ) +
            2 * Real.pi * (k.val : ℝ) * ((v.val : ℝ) - (w.val : ℝ)) / (2 * d + 1 : ℝ)) = 0 := by
        rw [← sum_cos_odd_eq_zero hd
          (2 * Real.pi * ((k.val : ℝ) * (v.val : ℝ) - (j.val : ℝ) * (u.val : ℝ)) /
            (2 * d + 1 : ℝ)) hndiv]
        exact Finset.sum_congr rfl fun w _ ↦ congrArg Real.cos (by push_cast; ring)
      rw [hsum_diff, mul_zero]

private lemma sum_fin_d_cos_odd (d : ℕ) (hd : 1 ≤ d) {r : ℤ}
    (hr : ¬ ((2 * d + 1 : ℕ) : ℤ) ∣ r) :
    (1 : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j ≠ 0),
      2 * Real.cos (2 * Real.pi * (r : ℝ) * (j.val : ℝ) / (2 * d + 1 : ℝ)) = 0 := by
  have h := sum_d_cos_odd d hd hr
  have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j ≠ 0),
      2 * Real.cos (2 * Real.pi * (r : ℝ) * (j.val : ℝ) / (2 * d + 1 : ℝ)) =
      2 * ∑ k ∈ Finset.Icc 1 d,
        Real.cos (2 * Real.pi * (r : ℝ) * (k : ℝ) / (2 * d + 1 : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
    · intro j hj
      have hj0 : j ≠ 0 := (Finset.mem_filter.mp hj).2
      have := Nat.pos_of_ne_zero (fun h0 ↦ hj0 (Fin.ext h0))
      exact Finset.mem_Icc.mpr ⟨this, by omega⟩
    · intro j₁ _ j₂ _ heq; exact Fin.ext heq
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      refine ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      intro h0; have hval := congrArg Fin.val h0
      rw [Fin.val_zero] at hval; dsimp only at hval; omega
    · intro _ _; rfl
  linarith

private lemma oddCycleIdem_sum {d : ℕ} (hd : 1 ≤ d) :
    ∑ j : Fin (d + 1), oddCycleIdem d j = (cycleGraph (2 * d + 1)).distMatrix 0 := by
  ext u v; rw [Matrix.sum_apply, distMatrix_zero, Matrix.one_apply]
  have hsplit : ∑ j : Fin (d + 1), oddCycleIdem d j u v =
      oddCycleIdem d 0 u v +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j ≠ 0), oddCycleIdem d j u v := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ oddCycleIdem d j u v) (Finset.mem_univ 0)]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp [Finset.mem_erase, Finset.mem_filter]
  rw [hsplit]
  have h0 : oddCycleIdem d 0 u v = 1 / (2 * d + 1 : ℝ) := by simp [oddCycleIdem]
  rw [h0]
  have hrest : ∀ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j ≠ 0),
      oddCycleIdem d j u v =
        (1 / (2 * d + 1 : ℝ)) * (2 * Real.cos (2 * Real.pi * (j.val : ℝ) *
          ((v - u).val : ℝ) / (2 * d + 1 : ℝ))) := fun j hj ↦ by
    have hj0 : j ≠ 0 := (Finset.mem_filter.mp hj).2
    simp only [oddCycleIdem, hj0, ↓reduceIte, Matrix.of_apply]; ring
  rw [Finset.sum_congr rfl hrest, ← Finset.mul_sum]
  have hn0 : (2 * (d : ℝ) + 1 : ℝ) ≠ 0 := by positivity
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, sub_self, Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div,
      Real.cos_zero, mul_one, Finset.sum_const]
    have hcard : (Finset.univ.filter (fun j : Fin (d + 1) ↦ j ≠ 0)).card = d := by
      have h0' := Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (d + 1)))
      have he : Finset.univ.erase (0 : Fin (d + 1)) =
          Finset.univ.filter (fun j : Fin (d + 1) ↦ j ≠ 0) := by
        ext j; simp [Finset.mem_erase, Finset.mem_filter]
      rw [he, Finset.card_univ, Fintype.card_fin] at h0'; exact h0'
    rw [hcard, nsmul_eq_mul]
    field_simp; ring
  · simp only [huv, ↓reduceIte]
    have hne0 : (v - u).val ≠ 0 := fun h0 ↦ huv (sub_eq_zero.mp (Fin.ext h0)).symm
    have hlt : (v - u).val < 2 * d + 1 := (v - u).isLt
    have hndiv : ¬ ((2 * d + 1 : ℕ) : ℤ) ∣ ((v - u).val : ℤ) :=
      odd_not_dvd_of_abs_lt (by omega) (by omega) (by omega)
    have hs := sum_fin_d_cos_odd d hd hndiv
    push_cast at hs
    have harg : ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j ≠ 0),
        2 * Real.cos (2 * Real.pi * (j.val : ℝ) * ((v - u).val : ℝ) / (2 * d + 1 : ℝ)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j ≠ 0),
          2 * Real.cos (2 * Real.pi * ((v - u).val : ℝ) * (j.val : ℝ) / (2 * d + 1 : ℝ)) :=
      Finset.sum_congr rfl fun j _ ↦ by congr 2; ring
    rw [harg]
    have hlin : (1 / (2 * (d : ℝ) + 1)) + (1 / (2 * (d : ℝ) + 1)) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j ≠ 0),
          2 * Real.cos (2 * Real.pi * ((v - u).val : ℝ) * (j.val : ℝ) / (2 * d + 1 : ℝ)) =
        (1 / (2 * (d : ℝ) + 1)) *
          (1 + ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j ≠ 0),
            2 * Real.cos (2 * Real.pi * ((v - u).val : ℝ) * (j.val : ℝ) /
              (2 * d + 1 : ℝ))) := by ring
    rw [hlin, hs, mul_zero]

private lemma oddCycleIdem_expand {d : ℕ} (hd : 1 ≤ d) (j : Fin (d + 1)) :
    (2 * d + 1 : ℝ) • oddCycleIdem d j =
      ∑ i : Fin (d + 1), oddCycleQMat d i j • (cycleGraph (2 * d + 1)).distMatrix i.val := by
  ext u v; rw [Matrix.smul_apply, smul_eq_mul]
  have hsum_apply : (∑ i : Fin (d + 1), oddCycleQMat d i j •
        (cycleGraph (2 * d + 1)).distMatrix i.val) u v =
      ∑ i : Fin (d + 1), oddCycleQMat d i j *
        (cycleGraph (2 * d + 1)).distMatrix i.val u v := by
    simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hsum_apply,
    Finset.sum_eq_single ⟨oddCycleDist d u v, Nat.lt_succ_of_le (oddCycleDist_le d u v)⟩]
  · rw [distMatrix_apply_of_edist_eq (edist_cycleGraph_odd hd u v), mul_one]
    have hn0 : (2 * (d : ℝ) + 1 : ℝ) ≠ 0 := by positivity
    by_cases hj : j = 0
    · subst hj
      simp only [oddCycleIdem, ↓reduceIte, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        mul_one, oddCycleQMat]
      field_simp
    · simp only [oddCycleIdem, oddCycleQMat, hj, ↓reduceIte, Matrix.of_apply]
      rw [cos_odd_dist]
      field_simp
  · intro i _ hi
    have hne : (cycleGraph (2 * d + 1)).edist u v ≠ (i.val : ℕ∞) := by
      rw [edist_cycleGraph_odd hd]; intro heq; exact hi (Fin.ext (Nat.cast_injective heq).symm)
    rw [distMatrix_apply_of_edist_ne hne, mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private noncomputable def chebV : ℕ → Polynomial ℝ
  | 0 => Polynomial.C 2
  | 1 => Polynomial.X
  | k + 2 => Polynomial.X * chebV (k + 1) - chebV k

private lemma chebV_natDegree : ∀ k : ℕ, (chebV k).natDegree = k
  | 0 => Polynomial.natDegree_C 2
  | 1 => Polynomial.natDegree_X
  | k + 2 => by
    have ih1 : (chebV (k + 1)).natDegree = k + 1 := chebV_natDegree (k + 1)
    have ih0 : (chebV k).natDegree = k := chebV_natDegree k
    have hne : chebV (k + 1) ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at ih1; omega
    have hdeg_mul : (Polynomial.X * chebV (k + 1)).natDegree = k + 2 := by
      rw [Polynomial.natDegree_X_mul hne, ih1]
    rw [chebV, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact hdeg_mul
    · rw [hdeg_mul, ih0]; omega

private lemma chebV_eval_two_mul_cos (φ : ℝ) :
    ∀ k : ℕ, (chebV k).eval (2 * Real.cos φ) = 2 * Real.cos ((k : ℝ) * φ)
  | 0 => by simp [chebV]
  | 1 => by simp [chebV]
  | k + 2 => by
    have ih1 := chebV_eval_two_mul_cos φ (k + 1)
    have ih0 := chebV_eval_two_mul_cos φ k
    simp only [chebV, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, ih1, ih0]
    have hcos : 2 * Real.cos φ * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * φ)) =
        2 * Real.cos (((k + 2 : ℕ) : ℝ) * φ) + 2 * Real.cos ((k : ℝ) * φ) := by
      rw [show ((k + 2 : ℕ) : ℝ) * φ = ((k + 1 : ℕ) : ℝ) * φ + φ by push_cast; ring,
        show (k : ℝ) * φ = ((k + 1 : ℕ) : ℝ) * φ - φ by push_cast; ring,
        Real.cos_add, Real.cos_sub]
      ring
    linarith

/-- The canonical $Q$-sequence `θ i = (2 / (2 * d + 1)) * cos (2π i / (2 * d + 1))` of the odd
cycle `cycleGraph (2 * d + 1)` (`1 ≤ d`). -/
theorem isQSequence_cycleGraph_odd {d : ℕ} (hd : 1 ≤ d) :
    IsQSequence (cycleGraph (2 * d + 1)) d
      (fun i ↦ (2 / (2 * d + 1 : ℝ)) * Real.cos (2 * Real.pi * (i.val : ℝ) / (2 * d + 1 : ℝ))) := by
  have hcard : (Fintype.card (Fin (2 * d + 1)) : ℝ) = (2 * d + 1 : ℝ) := by norm_num
  have hd_pos : 0 < d := hd
  have hmin1 : (⟨min 1 d, Nat.lt_succ_of_le (Nat.min_le_right 1 d)⟩ : Fin (d + 1)) =
      ⟨1, Nat.succ_lt_succ hd_pos⟩ := Fin.ext (Nat.min_eq_left hd)
  refine ⟨connected_cycleGraph_add_one (n := 2 * d), diam_cycleGraph_odd hd,
    oddCycleIdem d, oddCycleQMat d,
    ⟨oddCycleIdem_ne_zero d, oddCycleIdem_transpose d, oddCycleIdem_mul hd,
      oddCycleIdem_sum hd, ?_, ?_, ?_⟩, ?_⟩
  · rw [hcard]; simp [oddCycleIdem]
  · intro j; rw [hcard]; exact oddCycleIdem_expand hd j
  · intro _ j
    by_cases hj : j = 0
    · subst hj; exact ⟨Polynomial.C 1, Polynomial.natDegree_C 1, fun i ↦ by simp [oddCycleQMat]⟩
    · refine ⟨chebV j.val, chebV_natDegree j.val, fun i ↦ ?_⟩
      have hj1 : (⟨1, Nat.succ_lt_succ hd_pos⟩ : Fin (d + 1)) ≠ 0 := by
        intro h0; have := congrArg Fin.val h0; simp at this
      simp only [oddCycleQMat, hj, ↓reduceIte, hj1, Nat.cast_one, mul_one]
      have harg : 2 * Real.pi * (j.val : ℝ) * (i.val : ℝ) / (2 * d + 1 : ℝ) =
          (j.val : ℝ) * (2 * Real.pi * (i.val : ℝ) / (2 * d + 1 : ℝ)) := by ring
      rw [harg, chebV_eval_two_mul_cos]
  · rw [hmin1]
    have hexp := oddCycleIdem_expand hd ⟨1, Nat.succ_lt_succ hd_pos⟩
    have h1 := congrArg (((2 * d + 1 : ℝ)⁻¹) • ·) hexp
    have hn0 : (2 * (d : ℝ) + 1 : ℝ) ≠ 0 := by positivity
    rw [smul_smul, inv_mul_cancel₀ hn0, one_smul, Finset.smul_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
    congr 1
    have hj1 : (⟨1, Nat.succ_lt_succ hd_pos⟩ : Fin (d + 1)) ≠ 0 := by
      intro h0; have := congrArg Fin.val h0; simp at this
    simp only [oddCycleQMat, hj1, ↓reduceIte, Nat.cast_one, mul_one]
    ring

/-- Every odd cycle `cycleGraph (2 * d + 1)` (`1 ≤ d`) is $Q$-polynomial of diameter `d`. -/
theorem isQPolynomial_cycleGraph_odd {d : ℕ} (hd : 1 ≤ d) :
    (cycleGraph (2 * d + 1)).IsQPolynomial d :=
  (isQSequence_cycleGraph_odd hd).isQPolynomial

end QPolynomialOddCycle

/-! ### 3. Odd Cycles as Lewis Pseudoquotients (`3 ≤ d`) -/

section PseudoquotientOddCycle

private lemma exists_ne_zero_map_eq_zero_of_fin_succ :
    ∀ (n : ℕ) (L : (Fin (n + 1) → ℝ) → (Fin n → ℝ)),
      (∀ v w, L (v + w) = L v + L w) → (∀ (c : ℝ) (v : Fin (n + 1) → ℝ), L (c • v) = c • L v) →
      ∃ v : Fin (n + 1) → ℝ, v ≠ 0 ∧ L v = 0
  | 0, _, _, _ => ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), funext fun j ↦ j.elim0⟩
  | n + 1, L, hadd, hsmul => by
    have hzero : L 0 = 0 := by simpa using hsmul 0 0
    have hneg : ∀ v, L (-v) = -L v := fun v ↦ by
      have h : L (-v) + L v = 0 := by rw [← hadd, neg_add_cancel, hzero]
      exact eq_neg_of_add_eq_zero_left h
    have hsub : ∀ v w, L (v - w) = L v - L w := fun v w ↦ by
      rw [sub_eq_add_neg, hadd, hneg, sub_eq_add_neg]
    let e0 : Fin (n + 2) → ℝ := Pi.single 0 1
    by_cases he0 : L e0 = 0
    · exact ⟨e0, fun h ↦ by have h0 := congrFun h 0; simp [e0] at h0, he0⟩
    · obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), L e0 k ≠ 0 := by
        by_contra h; push Not at h; exact he0 (funext h)
      let consZero : (Fin (n + 1) → ℝ) → (Fin (n + 2) → ℝ) := fun v ↦
        Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) v
      let extVec : (Fin (n + 1) → ℝ) → (Fin (n + 2) → ℝ) := fun v ↦
        consZero v - (L (consZero v) k / L e0 k) • e0
      have hcons_add : ∀ v w, consZero (v + w) = consZero v + consZero w := fun v w ↦ by
        ext i; refine Fin.cases (by simp [consZero]) (by simp [consZero]) i
      have hcons_smul : ∀ (c : ℝ) (v : Fin (n + 1) → ℝ),
          consZero (c • v) = c • consZero v := fun c v ↦ by
        ext i; refine Fin.cases (by simp [consZero]) (by simp [consZero]) i
      let L' : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := fun v j ↦ L (extVec v) (k.succAbove j)
      have hL'_add : ∀ v w, L' (v + w) = L' v + L' w := by
        intro v w; ext j; dsimp only [L']
        have he : extVec (v + w) = extVec v + extVec w := by
          dsimp only [extVec]; rw [hcons_add, hadd]
          simp only [Pi.add_apply, add_div, add_smul]; abel
        rw [he, hadd]; rfl
      have hL'_smul : ∀ (c : ℝ) (v : Fin (n + 1) → ℝ), L' (c • v) = c • L' v := by
        intro c v; ext j; dsimp only [L']
        have he : extVec (c • v) = c • extVec v := by
          dsimp only [extVec]; rw [hcons_smul, hsmul]
          simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, smul_sub, smul_smul]
        rw [he, hsmul]; rfl
      obtain ⟨v, hv_ne, hv_eq⟩ := exists_ne_zero_map_eq_zero_of_fin_succ n L' hL'_add hL'_smul
      refine ⟨extVec v, ?_, funext fun i ↦ ?_⟩
      · intro h0; apply hv_ne; ext j
        have hsucc : extVec v j.succ = v j := by simp [extVec, consZero, e0]
        rw [h0, Pi.zero_apply] at hsucc
        exact hsucc.symm
      · by_cases hik : i = k
        · subst hik
          dsimp only [extVec]
          rw [hsub, hsmul]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [div_mul_cancel₀ _ hk, sub_self, Pi.zero_apply]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          exact congrFun hv_eq j

private lemma isQSequence_injective_local {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    {θ : Fin (d + 1) → ℝ} (hd : 0 < d) (h : IsQSequence G d θ) : Function.Injective θ := by
  rcases h with ⟨hconn, hdiam, E, Q, ⟨hne, _, horth, _, _, hExp, hpoly⟩, hE1⟩
  have _ : Nonempty V := hconn.nonempty
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hQ_ker : ∀ v : Fin (d + 1) → ℝ, Matrix.mulVec (Matrix.of Q) v = 0 → v = 0 := by
    intro v hv
    have hsumE : (∑ j : Fin (d + 1), v j • E j) = 0 := by
      have hsc : (Fintype.card V : ℝ) • (∑ j : Fin (d + 1), v j • E j) = 0 := by
        calc (Fintype.card V : ℝ) • (∑ j : Fin (d + 1), v j • E j)
            = ∑ j : Fin (d + 1), v j • ((Fintype.card V : ℝ) • E j) := by
              simp only [Finset.smul_sum, smul_comm (Fintype.card V : ℝ)]
          _ = ∑ j : Fin (d + 1), v j • ∑ i : Fin (d + 1), Q i j • G.distMatrix i.val :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hExp j]
          _ = ∑ i : Fin (d + 1), (∑ j : Fin (d + 1), Q i j * v j) • G.distMatrix i.val := by
              simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_smul]
              exact congrArg (· • G.distMatrix i.val) (Finset.sum_congr rfl fun _ _ ↦ by ring)
          _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
              have hi := congrFun hv i
              simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
              rw [hi, zero_smul]
      exact (smul_eq_zero.mp hsc).resolve_left hcard_ne
    ext k; have hmul : (∑ j : Fin (d + 1), v j • E j) * E k = 0 := by rw [hsumE, Matrix.zero_mul]
    rw [Finset.sum_mul, Finset.sum_eq_single k] at hmul
    · rw [Matrix.smul_mul, horth k k, ite_eq_left rfl] at hmul
      exact (smul_eq_zero.mp hmul).resolve_right (hne k)
    · intro j _ hjk; rw [Matrix.smul_mul, horth j k, ite_eq_right hjk, smul_zero]
    · intro hm; exact (hm (Finset.mem_univ k)).elim
  have hQ1_inj : Function.Injective (fun i : Fin (d + 1) ↦ Q i ⟨1, Nat.succ_lt_succ hd⟩) := by
    intro i₁ i₂ h12; dsimp only at h12; by_contra hne_i
    have hrow : ∀ j : Fin (d + 1), Q i₁ j = Q i₂ j := fun j ↦ by
      obtain ⟨q, _, hq⟩ := hpoly hd j; rw [hq i₁, hq i₂, h12]
    let L : (Fin (d + 1) → ℝ) → (Fin d → ℝ) :=
      fun v r ↦ Matrix.mulVec (Matrix.of Q) v (i₂.succAbove r)
    have hL_add : ∀ v w, L (v + w) = L v + L w := fun v w ↦ by
      ext r; simp only [L, Matrix.mulVec_add, Pi.add_apply]
    have hL_smul : ∀ (c : ℝ) (v : Fin (d + 1) → ℝ), L (c • v) = c • L v := fun c v ↦ by
      ext r; simp only [L, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    obtain ⟨v, hv_ne, hv_eq⟩ := exists_ne_zero_map_eq_zero_of_fin_succ d L hL_add hL_smul
    have hQv : Matrix.mulVec (Matrix.of Q) v = 0 := by
      ext i
      by_cases hi : i = i₂
      · subst hi
        obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne_i
        have h1 : Matrix.mulVec (Matrix.of Q) v i₁ = 0 := by rw [← hr]; exact congrFun hv_eq r
        simpa [Matrix.mulVec, dotProduct, hrow] using h1
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
        exact congrFun hv_eq r
    exact hv_ne (hQ_ker v hQv)
  have hmin1 : (⟨min 1 d, Nat.lt_succ_of_le (Nat.min_le_right 1 d)⟩ : Fin (d + 1)) =
      ⟨1, Nat.succ_lt_succ hd⟩ := Fin.ext (Nat.min_eq_left hd)
  rw [hmin1] at hE1
  have hθ_eq : ∀ i : Fin (d + 1), θ i = Q i ⟨1, Nat.succ_lt_succ hd⟩ / (Fintype.card V : ℝ) :=
    fun i ↦ eq_div_card_of_distMatrix hconn hdiam hE1 (hExp ⟨1, Nat.succ_lt_succ hd⟩) i
  intro i₁ i₂ hθ12
  exact hQ1_inj ((div_left_inj₀ hcard_ne).mp (by rw [← hθ_eq i₁, ← hθ_eq i₂, hθ12]))

private lemma unique_orth_idempotents {V : Type*} [Fintype V] {d : ℕ}
    {E F : Fin (d + 1) → Matrix V V ℝ}
    (hE_ne : ∀ j, E j ≠ 0) (hE_orth : ∀ j k, E j * E k = if j = k then E j else 0)
    (hF_ne : ∀ a, F a ≠ 0) (hF_orth : ∀ a b, F a * F b = if a = b then F a else 0)
    (hF_span : ∀ a, ∃ c : Fin (d + 1) → ℝ, F a = ∑ j, c j • E j) :
    ∃ σ : Equiv.Perm (Fin (d + 1)), ∀ a, F a = E (σ a) := by
  classical
  have hcoef : ∀ a, ∃ c : Fin (d + 1) → ℝ, F a = ∑ j, c j • E j ∧ ∀ j, c j = 0 ∨ c j = 1 :=
    fun a ↦ by
      obtain ⟨c, hc⟩ := hF_span a; refine ⟨c, hc, fun j ↦ ?_⟩
      have hmul : F a * E j = c j • E j := by
        rw [hc, Finset.sum_mul, Finset.sum_eq_single j]
        · rw [Matrix.smul_mul, hE_orth j j, ite_eq_left rfl]
        · intro l _ hlj; rw [Matrix.smul_mul, hE_orth l j, ite_eq_right hlj, smul_zero]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      have hsq : (F a * F a) * E j = (c j * c j) • E j := by
        rw [mul_assoc, hmul, Matrix.mul_smul, hmul, smul_smul]
      rw [hF_orth a a, ite_eq_left rfl, hmul] at hsq
      have hsub : (c j * c j - c j) • E j = 0 := by rw [sub_smul, hsq, sub_self]
      by_cases hz : c j * c j - c j = 0
      · rcases mul_eq_zero.mp (by linarith : c j * (c j - 1) = 0) with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (by linarith)
      · exfalso; apply hE_ne j
        have := congrArg ((c j * c j - c j)⁻¹ • ·) hsub
        rwa [smul_smul, inv_mul_cancel₀ hz, one_smul, smul_zero] at this
  choose c hc_eq hc_bin using hcoef
  let S : Fin (d + 1) → Finset (Fin (d + 1)) := fun a ↦ Finset.univ.filter fun j ↦ c a j = 1
  have hS_ne : ∀ a, (S a).Nonempty := fun a ↦ by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hF_ne a (hc_eq a ▸ Finset.sum_eq_zero fun j _ ↦ ?_)
    rcases hc_bin a j with h0 | h1
    · rw [h0, zero_smul]
    · exact (Finset.notMem_empty j (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)).elim
  have hS_disj : ∀ a b, a ≠ b → Disjoint (S a) (S b) := fun a b hab ↦ by
    rw [Finset.disjoint_left]; intro j hja hjb
    have hmul : ∀ x, c x j = 1 → F x * E j = E j := fun x hx ↦ by
      rw [hc_eq x, Finset.sum_mul, Finset.sum_eq_single j]
      · rw [Matrix.smul_mul, hE_orth j j, ite_eq_left rfl, hx, one_smul]
      · intro l _ hlj; rw [Matrix.smul_mul, hE_orth l j, ite_eq_right hlj, smul_zero]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    have h0 : (F a * F b) * E j = 0 := by rw [hF_orth a b, ite_eq_right hab, zero_mul]
    rw [mul_assoc, hmul b (Finset.mem_filter.mp hjb).2,
      hmul a (Finset.mem_filter.mp hja).2] at h0
    exact hE_ne j h0
  have hsum_le : (∑ a : Fin (d + 1), (S a).card) ≤ d + 1 := by
    rw [← Finset.card_biUnion (fun a _ b _ hab ↦ hS_disj a b hab)]
    exact (Finset.card_le_univ _).trans (by simp)
  have hcard1 : ∀ a, (S a).card = 1 := fun a ↦ by
    have hge1 : ∀ x, 1 ≤ (S x).card := fun x ↦ Finset.card_pos.mpr (hS_ne x)
    by_contra hne1
    have hrest : d ≤ ∑ b ∈ Finset.univ.erase a, (S b).card := by
      have := Finset.sum_le_sum (s := Finset.univ.erase a) (fun b _ ↦ hge1 b)
      have hce : (Finset.univ.erase a).card = d := by
        have h0 := Finset.card_erase_of_mem (Finset.mem_univ a)
        rw [Finset.card_univ, Fintype.card_fin] at h0; exact h0
      simpa [hce] using this
    have hsplit : ∑ b : Fin (d + 1), (S b).card =
        (S a).card + ∑ b ∈ Finset.univ.erase a, (S b).card :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
    have := hge1 a; omega
  choose f hf using fun a ↦ Finset.card_eq_one.mp (hcard1 a)
  have hfinj : Function.Injective f := fun a b hab ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (hS_disj a b hne)
      (by rw [hf a]; exact Finset.mem_singleton_self _)
      (by rw [hab, hf b]; exact Finset.mem_singleton_self _)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), fun a ↦ ?_⟩
  rw [hc_eq a, Finset.sum_eq_single (f a)]
  · have hm : f a ∈ S a := by rw [hf a]; exact Finset.mem_singleton_self _
    rw [(Finset.mem_filter.mp hm).2, one_smul]; rfl
  · intro j _ hjne
    rcases hc_bin a j with h0 | h1
    · rw [h0, zero_smul]
    · have hm : j ∈ S a := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩
      rw [hf a, Finset.mem_singleton] at hm; exact (hjne hm).elim
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma oddCycle_distMatrix_span {d : ℕ} (hd : 1 ≤ d) (i : Fin (d + 1)) :
    ∃ c : Fin (d + 1) → ℝ,
      (cycleGraph (2 * d + 1)).distMatrix i.val = ∑ j : Fin (d + 1), c j • oddCycleIdem d j := by
  by_cases hi0 : i = 0
  · subst hi0; refine ⟨fun _ ↦ 1, ?_⟩
    simp only [Fin.val_zero, one_smul, oddCycleIdem_sum hd]
  · refine ⟨fun j ↦ if j = 0 then 2 else
        2 * Real.cos (2 * Real.pi * (j.val : ℝ) * (i.val : ℝ) / (2 * d + 1 : ℝ)), ?_⟩
    ext u v
    have hsum_apply : (∑ j : Fin (d + 1), (if j = 0 then (2 : ℝ) else
          2 * Real.cos (2 * Real.pi * (j.val : ℝ) * (i.val : ℝ) / (2 * d + 1 : ℝ))) •
            oddCycleIdem d j) u v =
        2 * oddCycleIdem d 0 u v +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j ≠ 0),
            (2 * Real.cos (2 * Real.pi * (j.val : ℝ) * (i.val : ℝ) / (2 * d + 1 : ℝ))) *
              oddCycleIdem d j u v := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (d + 1)))]
      simp only [↓reduceIte]
      congr 1; refine Finset.sum_congr (by ext j; simp [Finset.mem_erase, Finset.mem_filter]) ?_
      intro j hj
      have hj0 : j ≠ 0 := (Finset.mem_filter.mp hj).2
      simp [hj0]
    rw [hsum_apply]
    set m : ℕ := oddCycleDist d u v
    have hm_le : m ≤ d := oddCycleDist_le d u v
    have hcos_uv : ∀ j : Fin (d + 1), j ≠ 0 →
        oddCycleIdem d j u v =
          (2 / (2 * d + 1 : ℝ)) *
            Real.cos (2 * Real.pi * (j.val : ℝ) * (m : ℝ) / (2 * d + 1 : ℝ)) := fun j hj ↦ by
      simp only [oddCycleIdem, hj, ↓reduceIte, Matrix.of_apply]; rw [cos_odd_dist]
    have h0 : oddCycleIdem d 0 u v = 1 / (2 * d + 1 : ℝ) := by simp [oddCycleIdem]
    rw [h0]
    have hpair : ∀ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j ≠ 0),
        (2 * Real.cos (2 * Real.pi * (j.val : ℝ) * (i.val : ℝ) / (2 * d + 1 : ℝ))) *
            oddCycleIdem d j u v =
          (2 / (2 * d + 1 : ℝ)) *
            Real.cos (2 * Real.pi * (((m : ℤ) + (i.val : ℤ) : ℤ) : ℝ) *
                (j.val : ℝ) / (2 * d + 1 : ℝ)) +
          (2 / (2 * d + 1 : ℝ)) *
            Real.cos (2 * Real.pi * (((m : ℤ) - (i.val : ℤ) : ℤ) : ℝ) *
                (j.val : ℝ) / (2 * d + 1 : ℝ)) := by
      intro j hj
      rw [hcos_uv j (Finset.mem_filter.mp hj).2]
      have harg_add : 2 * Real.pi * (((m : ℤ) + (i.val : ℤ) : ℤ) : ℝ) *
            (j.val : ℝ) / (2 * d + 1 : ℝ) =
          2 * Real.pi * (j.val : ℝ) * (m : ℝ) / (2 * d + 1 : ℝ) +
            2 * Real.pi * (j.val : ℝ) * (i.val : ℝ) / (2 * d + 1 : ℝ) := by
        push_cast; ring
      have harg_sub : 2 * Real.pi * (((m : ℤ) - (i.val : ℤ) : ℤ) : ℝ) *
            (j.val : ℝ) / (2 * d + 1 : ℝ) =
          2 * Real.pi * (j.val : ℝ) * (m : ℝ) / (2 * d + 1 : ℝ) -
            2 * Real.pi * (j.val : ℝ) * (i.val : ℝ) / (2 * d + 1 : ℝ) := by
        push_cast; ring
      rw [harg_add, harg_sub, Real.cos_add, Real.cos_sub]; ring
    rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hi1 : 1 ≤ i.val ∧ i.val ≤ d :=
      ⟨Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h)), by omega⟩
    have hndiv_add : ¬ ((2 * d + 1 : ℕ) : ℤ) ∣ ((m : ℤ) + (i.val : ℤ)) :=
      odd_not_dvd_of_abs_lt (by omega) (by omega) (by omega)
    have hcos_sum : ∀ {r : ℤ}, ¬ ((2 * d + 1 : ℕ) : ℤ) ∣ r →
        ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j ≠ 0),
          Real.cos (2 * Real.pi * (r : ℝ) * (j.val : ℝ) / (2 * d + 1 : ℝ)) = -(1 / 2) := by
      intro r hr
      have hs := sum_fin_d_cos_odd d hd hr
      rw [← Finset.mul_sum] at hs
      linarith
    rw [distMatrix_apply, edist_cycleGraph_odd hd]
    change (if (m : ℕ∞) = (i.val : ℕ∞) then (1 : ℝ) else 0) = _
    have hn0 : (2 * (d : ℝ) + 1 : ℝ) ≠ 0 := by positivity
    by_cases hmi : m = i.val
    · rw [hmi, ite_eq_left rfl]
      rw [hmi] at hndiv_add
      have hcard : (Finset.univ.filter (fun j : Fin (d + 1) ↦ j ≠ 0)).card = d := by
        have h0' := Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (d + 1)))
        have he : Finset.univ.erase (0 : Fin (d + 1)) =
            Finset.univ.filter (fun j : Fin (d + 1) ↦ j ≠ 0) := by
          ext j; simp [Finset.mem_erase, Finset.mem_filter]
        rw [he, Finset.card_univ, Fintype.card_fin] at h0'; exact h0'
      have hsub_zero_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j ≠ 0),
          Real.cos (2 * Real.pi * (((i.val : ℤ) - (i.val : ℤ) : ℤ) : ℝ) *
            (j.val : ℝ) / (2 * d + 1 : ℝ)) = d := by
        have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j ≠ 0),
            Real.cos (2 * Real.pi * (((i.val : ℤ) - (i.val : ℤ) : ℤ) : ℝ) *
              (j.val : ℝ) / (2 * d + 1 : ℝ)) = 1 := fun j _ ↦ by
          rw [sub_self, Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
      rw [hcos_sum hndiv_add, hsub_zero_sum]
      field_simp; ring
    · have hne : (m : ℕ∞) ≠ (i.val : ℕ∞) := by exact_mod_cast hmi
      rw [ite_eq_right hne]
      have hndiv_sub : ¬ ((2 * d + 1 : ℕ) : ℤ) ∣ ((m : ℤ) - (i.val : ℤ)) :=
        odd_not_dvd_of_abs_lt (by omega) (by omega) (by omega)
      rw [hcos_sum hndiv_add, hcos_sum hndiv_sub]
      ring

/-- Every odd cycle `cycleGraph (2 * d + 1)` (`3 ≤ d`) is a Lewis pseudoquotient of diameter `d`
with extended diameter `D = 2 * d + 1`. -/
theorem isPseudoquotientWith_cycleGraph_odd {d : ℕ} (hd : 3 ≤ d) :
    IsPseudoquotientWith (cycleGraph (2 * d + 1)) d (2 * d + 1) := by
  have hd1 : 1 ≤ d := by omega
  have hconn : (cycleGraph (2 * d + 1)).Connected := connected_cycleGraph_add_one (n := 2 * d)
  have hdiam : (cycleGraph (2 * d + 1)).diam = d := diam_cycleGraph_odd hd1
  have hcard : (Fintype.card (Fin (2 * d + 1)) : ℝ) = (2 * d + 1 : ℝ) := by norm_num
  have hn0 : (2 * (d : ℝ) + 1 : ℝ) ≠ 0 := by positivity
  refine ⟨hd, Or.inr rfl, isQPolynomial_cycleGraph_odd hd1,
    ⟨2, oddCycleArray d, isDistanceRegular_cycleGraph_odd hd1⟩, fun _ θ lam hθ hrec ↦ ?_⟩
  have hinj : Function.Injective θ := isQSequence_injective_local (by omega) hθ
  rcases hθ with ⟨_, _, E, Q, ⟨hE_ne, _, hE_orth, _, hE0, hE_exp, _⟩, hE1⟩
  choose cA hcA using fun i : Fin (d + 1) ↦ oddCycle_distMatrix_span hd1 i
  have hE_span : ∀ a : Fin (d + 1), ∃ c : Fin (d + 1) → ℝ,
      E a = ∑ j : Fin (d + 1), c j • oddCycleIdem d j := by
    intro a; refine ⟨fun j ↦ (2 * d + 1 : ℝ)⁻¹ * ∑ i : Fin (d + 1), Q i a * cA i j, ?_⟩
    have h1 : E a = (2 * d + 1 : ℝ)⁻¹ •
        ∑ i : Fin (d + 1), Q i a • (cycleGraph (2 * d + 1)).distMatrix i.val := by
      have ha := hE_exp a; rw [hcard] at ha
      rw [← ha, smul_smul, inv_mul_cancel₀ hn0, one_smul]
    rw [h1]; simp_rw [hcA, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_smul, Finset.mul_sum]
  obtain ⟨σ, hσ⟩ := unique_orth_idempotents (oddCycleIdem_ne_zero d) (oddCycleIdem_mul hd1)
    hE_ne hE_orth hE_span
  have hσ0 : σ 0 = 0 := by
    by_contra hne
    have h0 : E 0 * oddCycleIdem d 0 = 0 := by
      rw [hσ 0, oddCycleIdem_mul hd1 (σ 0) 0, ite_eq_right hne]
    have hEq : E 0 = oddCycleIdem d 0 := by
      have hE0' : E 0 =
          ((Fintype.card (Fin (2 * d + 1)) : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := hE0
      rw [hE0', hcard]; simp [oddCycleIdem]
    have hsq : E 0 * oddCycleIdem d 0 = oddCycleIdem d 0 := by
      rw [hEq, oddCycleIdem_mul hd1 0 0, ite_eq_left rfl]
    exact oddCycleIdem_ne_zero d 0 (hsq.symm.trans h0)
  have hσ1_ne0 : σ ⟨1, by omega⟩ ≠ 0 :=
    fun h ↦ absurd (σ.injective (h.trans hσ0.symm)) (by
      intro heq; have := congrArg Fin.val heq; simp at this)
  set k : ℕ := (σ ⟨1, by omega⟩).val
  have hmin1 : (⟨min 1 d, Nat.lt_succ_of_le (Nat.min_le_right 1 d)⟩ : Fin (d + 1)) =
      ⟨1, by omega⟩ := Fin.ext (Nat.min_eq_left hd1)
  rw [hmin1] at hE1
  have hθ_eq : ∀ i : Fin (d + 1),
      θ i = (2 / (2 * d + 1 : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * (i.val : ℝ) /
        (2 * d + 1 : ℝ)) := by
    have hF1 : (2 * d + 1 : ℝ) • oddCycleIdem d (σ ⟨1, by omega⟩) =
        ∑ i : Fin (d + 1),
          (2 * Real.cos (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / (2 * d + 1 : ℝ))) •
            (cycleGraph (2 * d + 1)).distMatrix i.val := by
      rw [oddCycleIdem_expand hd1 (σ ⟨1, by omega⟩)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [oddCycleQMat, hσ1_ne0, ↓reduceIte, k]
    have hE1' : E ⟨1, by omega⟩ = oddCycleIdem d (σ ⟨1, by omega⟩) := hσ ⟨1, by omega⟩
    rw [← hE1', ← hcard] at hF1
    intro i
    rw [eq_div_card_of_distMatrix hconn hdiam hE1 hF1 i, hcard]
    ring
  set α : ℝ := 2 * Real.pi * (k : ℝ) / (2 * d + 1 : ℝ)
  have hden_ne : 1 + 2 * Real.cos α ≠ 0 := by
    intro h0
    have hcos : Real.cos α = -1 / 2 := by linarith
    have hcos2 : Real.cos (2 * α) = -1 / 2 := by
      rw [Real.cos_two_mul, hcos]; norm_num
    have h12 : θ ⟨1, by omega⟩ = θ ⟨2, by omega⟩ := by
      rw [hθ_eq, hθ_eq]
      have ha1 : 2 * Real.pi * (k : ℝ) * ((⟨1, by omega⟩ : Fin (d + 1)).val : ℝ) /
          (2 * d + 1 : ℝ) = α := by dsimp [α]; norm_num
      have ha2 : 2 * Real.pi * (k : ℝ) * ((⟨2, by omega⟩ : Fin (d + 1)).val : ℝ) /
          (2 * d + 1 : ℝ) = 2 * α := by dsimp [α]; ring
      rw [ha1, ha2, hcos, hcos2]
    have hfin := congrArg Fin.val (hinj h12)
    simp at hfin
  set lam₀ : ℝ := (1 + 2 * Real.cos α)⁻¹
  have hcos_rec : ∀ m : ℕ,
      Real.cos (2 * Real.pi * (k : ℝ) * ((m + 1 : ℕ) : ℝ) / (2 * d + 1 : ℝ)) -
        Real.cos (2 * Real.pi * (k : ℝ) * ((m + 2 : ℕ) : ℝ) / (2 * d + 1 : ℝ)) =
      lam₀ * (Real.cos (2 * Real.pi * (k : ℝ) * (m : ℝ) / (2 * d + 1 : ℝ)) -
        Real.cos (2 * Real.pi * (k : ℝ) * ((m + 3 : ℕ) : ℝ) / (2 * d + 1 : ℝ))) := fun m ↦ by
    have hkey : (1 + 2 * Real.cos α) *
        (Real.cos ((m + 1 : ℝ) * α) - Real.cos ((m + 2 : ℝ) * α)) =
        Real.cos ((m : ℝ) * α) - Real.cos ((m + 3 : ℝ) * α) := by
      have ha : 2 * Real.cos α * Real.cos ((m + 1 : ℝ) * α) =
          Real.cos ((m + 2 : ℝ) * α) + Real.cos ((m : ℝ) * α) := by
        rw [show (m + 2 : ℝ) * α = (m + 1 : ℝ) * α + α by ring,
          show (m : ℝ) * α = (m + 1 : ℝ) * α - α by ring, Real.cos_add, Real.cos_sub]; ring
      have hb : 2 * Real.cos α * Real.cos ((m + 2 : ℝ) * α) =
          Real.cos ((m + 3 : ℝ) * α) + Real.cos ((m + 1 : ℝ) * α) := by
        rw [show (m + 3 : ℝ) * α = (m + 2 : ℝ) * α + α by ring,
          show (m + 1 : ℝ) * α = (m + 2 : ℝ) * α - α by ring, Real.cos_add, Real.cos_sub]; ring
      linarith
    have harg : ∀ n : ℕ, 2 * Real.pi * (k : ℝ) * (n : ℝ) / (2 * d + 1 : ℝ) = (n : ℝ) * α :=
      fun n ↦ by dsimp [α]; ring
    have hgoal : (1 + 2 * Real.cos α) *
        (Real.cos (2 * Real.pi * (k : ℝ) * ((m + 1 : ℕ) : ℝ) / (2 * d + 1 : ℝ)) -
          Real.cos (2 * Real.pi * (k : ℝ) * ((m + 2 : ℕ) : ℝ) / (2 * d + 1 : ℝ))) =
        Real.cos (2 * Real.pi * (k : ℝ) * (m : ℝ) / (2 * d + 1 : ℝ)) -
          Real.cos (2 * Real.pi * (k : ℝ) * ((m + 3 : ℕ) : ℝ) / (2 * d + 1 : ℝ)) := by
      rw [harg (m + 1), harg (m + 2), harg m, harg (m + 3)]; push_cast; exact hkey
    dsimp only [lam₀]; rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hden_ne]; exact hgoal.symm
  have hrec₀ : SatisfiesLeonardRecurrence d θ lam₀ := by
    rw [satisfiesLeonardRecurrence_iff]
    exact ⟨inv_ne_zero hden_ne, fun m _ ↦ by
      rw [hθ_eq, hθ_eq, hθ_eq, hθ_eq]; linear_combination (2 / (2 * d + 1 : ℝ)) * hcos_rec m⟩
  have hθ03 : θ ⟨0, by omega⟩ ≠ θ ⟨3, by omega⟩ :=
    fun heq ↦ by have h := congrArg Fin.val (hinj heq); simp at h
  have hlam_eq : lam = lam₀ := hrec.unique_param hd hrec₀ hθ03
  subst hlam_eq
  have hext_eq : ∀ i : Fin (2 * d + 2),
      extendQSequence d (2 * d + 1) (Or.inr rfl) θ i =
        (2 / (2 * d + 1 : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * (i.val : ℝ) /
          (2 * d + 1 : ℝ)) := fun i ↦ by
    by_cases hi : i.val ≤ d
    · rw [extendQSequence_of_le _ _ _ _ _ hi, hθ_eq]
    · rw [extendQSequence_of_gt _ _ _ _ _ (Nat.lt_of_not_ge hi), hθ_eq]; congr 1
      have hsub : ((2 * d + 1 - i.val : ℕ) : ℝ) = (2 * d + 1 : ℝ) - (i.val : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have heq : 2 * Real.pi * (k : ℝ) * ((2 * d + 1 - i.val : ℕ) : ℝ) / (2 * d + 1 : ℝ) =
          -(2 * Real.pi * (k : ℝ) * (i.val : ℝ) / (2 * d + 1 : ℝ)) +
            ((k : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hsub]; push_cast; field_simp; ring
      rw [heq, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  rw [satisfiesLeonardRecurrence_iff]
  exact ⟨inv_ne_zero hden_ne, fun m _ ↦ by
    rw [hext_eq, hext_eq, hext_eq, hext_eq]
    linear_combination (2 / (2 * d + 1 : ℝ)) * hcos_rec m⟩

/-- Every odd cycle `cycleGraph (2 * d + 1)` (`3 ≤ d`) is a Lewis pseudoquotient of diameter
`d`. -/
theorem isPseudoquotient_cycleGraph_odd {d : ℕ} (hd : 3 ≤ d) :
    IsPseudoquotient (cycleGraph (2 * d + 1)) d :=
  (isPseudoquotientWith_cycleGraph_odd hd).isPseudoquotient

end PseudoquotientOddCycle

end PaperLib.SimpleGraph

end
